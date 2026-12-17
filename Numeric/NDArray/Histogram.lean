/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.NDArray.Search
import all Numeric.NDArray.Search

/-!
# `bincount` and `digitize`

* `bincount?` is NumPy's `bincount(x, minlength)`: entry `v` of the result is the number of entries
  of `x` equal to `v` (`counts`), for `v` below `max(max x + 1, minlength)`. With weights
  (`bincountWeights?`), entry `v` is the sum, in `float64` and in the order of `x`, of the weights of
  the entries equal to `v` (`weightedCounts`), as NumPy's loop `out[x[i]] += w[i]`. The entries of
  `x` are converted to `int64` as NumPy does, and must not be negative.
* `digitize?` is NumPy's `digitize(x, bins, right)`: `searchsorted` in `bins`, on the side `right`
  if `right` is false (and `left` otherwise), after NumPy's check that `bins`, converted to
  `float64`, is monotonic (`monotonicity`); for decreasing bins, the search is in the reversed bins,
  and the result is subtracted from the number of bins.
-/

public section

universe u

namespace Numeric

theorem size_foldl_of_size {β γ : Type} (xs : List β) (step : Array γ → β → Array γ)
    (h : ∀ acc b, (step acc b).size = acc.size) (init : Array γ) :
    (xs.foldl step init).size = init.size := by
  induction xs generalizing init with
  | nil => rfl
  | cons b xs ih => rw [List.foldl_cons, ih, h]

/-- The number of occurrences of each value `v < len` in `xs`, computed in one pass
(`getElem_counts`). -/
@[expose] def counts (xs : List Nat) (len : Nat) : Array Nat :=
  xs.foldl (fun acc v => acc.modify v (· + 1)) (Array.replicate len 0)

/-- The sums, in the order of `xs`, of the weights of the occurrences of each value `v < len`. -/
@[expose] def weightedCounts (xs : List (Nat × Float)) (len : Nat) : Array Float :=
  xs.foldl (fun acc p => acc.modify p.1 (· + p.2)) (Array.replicate len 0)

/-- The length of `bincount`: one more than the largest value, at least `minlength`. -/
@[expose] def bincountLength (xs : List Nat) (minlength : Nat) : Nat :=
  max (xs.foldl (fun m v => max m (v + 1)) 0) minlength

/-- NumPy's check that the bins are monotonic (`check_array_monotonic`): `1` if non-decreasing (also
when all the bins are equal, or there are none), `-1` if non-increasing, `0` otherwise. The first
bins equal to the first one are skipped, and the direction is given by the next one. -/
@[expose] def monotonicity : List Float → Int
  | [] => 1
  | x :: rest =>
    match rest.dropWhile (· == x) with
    | [] => 1
    | y :: more => if x < y then (if increasingFrom y more then 1 else 0)
      else (if decreasingFrom y more then -1 else 0)
where
  /-- Whether no bin is smaller than the previous one. -/
  increasingFrom (last : Float) : List Float → Bool
    | [] => true
    | n :: ns => if last > n then false else increasingFrom n ns
  /-- Whether no bin is larger than the previous one. -/
  decreasingFrom (last : Float) : List Float → Bool
    | [] => true
    | n :: ns => if last < n then false else decreasingFrom n ns

namespace NDArray

variable {α : Type} [Storage α]

/-- The entries of `x` as positions, if `x` is 1-dimensional and has no negative entry (after
NumPy's conversion to `int64`). -/
def binValues? [AsType α Int64] (x : NDArray α) : Option (List Nat) :=
  if x.ndim ≠ 1 then none
  else
    let vs := x.toList.map fun v => (AsType.cast v : Int64).toInt
    if vs.all (0 ≤ ·) then some (vs.map Int.toNat) else none

/-- NumPy's `bincount(x, minlength)`. `none` where NumPy raises: `x` not 1-dimensional, or a
negative entry. -/
def bincount? [AsType α Int64] (x : NDArray α) (minlength : Nat := 0) : Option (NDArray Nat) := do
  let vs ← x.binValues?
  let len := bincountLength vs minlength
  return ofArray [len] (counts vs len) (by
    rw [counts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..), Array.size_replicate]; simp)

/-- NumPy's `bincount(x, weights, minlength)`: the weights converted to `float64`. `none` where
NumPy raises, or if the weights do not have the length of `x`. NumPy ignores the weights of an empty
`x` and then returns `bincount? x minlength`, in `int64`. -/
def bincountWeights? {β : Type} [Storage β] [AsType α Int64] [AsType β Float] (x : NDArray α)
    (w : NDArray β) (minlength : Nat := 0) : Option (NDArray Float) := do
  let vs ← x.binValues?
  if w.ndim ≠ 1 ∨ w.toList.length ≠ vs.length then none
  else
    let len := bincountLength vs minlength
    return ofArray [len] (weightedCounts (vs.zip (w.toList.map AsType.cast)) len)
      (by
        rw [weightedCounts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..),
          Array.size_replicate]; simp)

/-- NumPy's `digitize(x, bins, right)`. `none` where NumPy raises: `bins` not 1-dimensional or not
monotonic. -/
def digitize? [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool := false) :
    Option (NDArray Nat) :=
  if bins.ndim ≠ 1 then none
  else
    match monotonicity (bins.toList.map AsType.cast) with
    | 1 => some (searchsorted bins x !right)
    | -1 =>
      let rev := ofArray [bins.toArray.size] bins.toArray.reverse (by simp)
      some ((searchsorted rev x !right).map (bins.toArray.size - ·))
    | _ => none

end NDArray

end Numeric
