/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Array
public import Numeric.Cast
public import Numeric.NDArray.Search
public import Numeric.NDArray.Creation
public import Numeric.NDArray.Statistics
public import Numeric.NDArray.Histogram.Impl
public import Numeric.Properties.NDArray.Histogram.Impl
import all Numeric.NDArray.Search
import all Numeric.NDArray.Histogram.Impl

/-!
# `bincount`, `digitize` and `histogram`

* `bincount?` is NumPy's `bincount(x, minlength)`: entry `v` of the result is the number of entries
  of `x` equal to `v` (`counts`), for `v` below `max(max x + 1, minlength)`. With weights
  (`bincountWeights?`), entry `v` is the sum, in `float64` and in the order of `x`, of the weights of
  the entries equal to `v` (`weightedCounts`), as NumPy's loop `out[x[i]] += w[i]`. The entries of
  `x` are converted to `int64` as NumPy does, and must not be negative.
* `digitize?` is NumPy's `digitize(x, bins, right)`: `searchsorted` in `bins`, on the side `right`
  if `right` is false (and `left` otherwise), after NumPy's check that `bins`, converted to
  `float64`, is monotonic (`monotonicity`); for decreasing bins, the search is in the reversed bins,
  and the result is subtracted from the number of bins.
* `histogram?` is NumPy's `histogram(a, bins, range, weights)` with a number of bins, for `float64`
  and integer entries: the edges are `linspace` of the range (by default the minimum and maximum
  entries, widened by `0.5` on each side when they are equal), and each entry in the range goes to
  the bin NumPy computes (`histBin`: the index `(x - first) / width * n` rounded down, then corrected
  by comparing `x` with the edges). With weights, the counts are sums in `float64`, by blocks of
  `65536` entries as in NumPy.

These operations are compositions of specified operations (`ofArray`, `searchsorted`, `linspace`,
`min?`, `max?`) with folds of lists, exposed so that the kernel evaluates them where their
arithmetic reduces: on integers, `bincount?`, and `digitize?` with a conversion to `float64` that
the kernel evaluates. `bincount?` and `bincountWeights?` are specifications with `@[csimp]` twins
(`Numeric.NDArray.Histogram.Impl`), which read the buffers in place instead of lists of entries.
-/

public section

universe u

namespace Numeric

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
@[expose] def binValues? [AsType α Int64] (x : NDArray α) : Option (List Nat) :=
  if x.ndim ≠ 1 then none
  else
    let vs := x.toList.map fun v => (AsType.cast v : Int64).toInt
    if vs.all (0 ≤ ·) then some (vs.map Int.toNat) else none

/-- NumPy's `bincount(x, minlength)`. `none` where NumPy raises: `x` not 1-dimensional, or a
negative entry. This is the specification; the code is `bincountImpl?`
(`bincount?_eq_bincountImpl?`). -/
@[expose] noncomputable def bincount? [AsType α Int64] (x : NDArray α) (minlength : Nat := 0) : Option (NDArray Nat) := do
  let vs ← x.binValues?
  let len := bincountLength vs minlength
  return ofArray [len] (counts vs len) (by
    rw [counts, List.size_foldl_eq_size_of_size_eq _ _ (fun _ _ => Array.size_modify ..), Array.size_replicate]; simp)

/-- NumPy's `bincount(x, weights, minlength)`: the weights converted to `float64`. `none` where
NumPy raises, or if the weights do not have the length of `x`. NumPy ignores the weights of an empty
`x` and then returns `bincount? x minlength`, in `int64`. This is the specification; the code is
`bincountWeightsImpl?` (`bincountWeights?_eq_bincountWeightsImpl?`). -/
@[expose] noncomputable def bincountWeights? {β : Type} [Storage β] [AsType α Int64] [AsType β Float] (x : NDArray α)
    (w : NDArray β) (minlength : Nat := 0) : Option (NDArray Float) := do
  let vs ← x.binValues?
  if w.ndim ≠ 1 ∨ w.toList.length ≠ vs.length then none
  else
    let len := bincountLength vs minlength
    return ofArray [len] (weightedCounts (vs.zip (w.toList.map AsType.cast)) len)
      (by
        rw [weightedCounts, List.size_foldl_eq_size_of_size_eq _ _ (fun _ _ => Array.size_modify ..),
          Array.size_replicate]; simp)

/-- The code of `bincount?` computes `bincount?`. -/
@[csimp] theorem bincount?_eq_bincountImpl? : @bincount? = @bincountImpl? := by
  funext α _ _ x minlength
  unfold bincount? bincountImpl? binValues?
  have hb : (x.toList.map fun v => (AsType.cast v : Int64).toInt) = x.toList.map binInt := rfl
  by_cases h1 : x.ndim ≠ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte, hb, ← binsNonneg_eq]
    split
    · simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      refine ext_iff'.2 ⟨by dsimp only; rw [shape_ofArray, binsLength_eq]; rfl, ?_⟩
      rw [toArray_ofArray]
      show _ = Storage.toArray (binCountsBuf ..)
      rw [toArray_binCountsBuf, binsLength_eq]
      rfl
    · simp

/-- The code of `bincountWeights?` computes `bincountWeights?`. -/
@[csimp] theorem bincountWeights?_eq_bincountWeightsImpl? :
    @bincountWeights? = @bincountWeightsImpl? := by
  funext α _ β _ _ _ x w minlength
  unfold bincountWeights? bincountWeightsImpl? binValues?
  have hb : (x.toList.map fun v => (AsType.cast v : Int64).toInt) = x.toList.map binInt := rfl
  by_cases h1 : x.ndim ≠ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte, hb, ← binsNonneg_eq]
    split
    · have hl : (List.map Int.toNat (List.map binInt x.toList)).length = x.shape.size := by
        simp [toList]
      have hw : w.toList.length = w.shape.size := by simp [toList]
      simp only [Option.bind_eq_bind, Option.bind_some, hl, hw]
      split
      · rfl
      · rename_i hcond
        simp only [Option.pure_def, Option.some.injEq]
        refine ext_iff'.2 ⟨by dsimp only; rw [shape_ofArray, binsLength_eq]; rfl, ?_⟩
        rw [toArray_ofArray]
        show _ = Storage.toArray (binWeightsBuf x w (by lia) _)
        rw [toArray_binWeightsBuf, binsLength_eq]
        rfl
    · simp

/-- NumPy's `digitize(x, bins, right)`. `none` where NumPy raises: `bins` not 1-dimensional or not
monotonic. -/
@[expose] def digitize? [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool := false) :
    Option (NDArray Nat) :=
  if bins.ndim ≠ 1 then none
  else
    match monotonicity (bins.toList.map AsType.cast) with
    | 1 => some (searchsorted bins x !right)
    | -1 =>
      let rev := ofArray [bins.toArray.size] bins.toArray.reverse (by simp)
      some ((searchsorted rev x !right).map (bins.toArray.size - ·))
    | _ => none

/-- The bin of the entry `x` (in the range) among `n` bins of edges `edges`, as NumPy's
`histogram` computes it. -/
@[expose] def histBin (edges : Array Float) (first denom : Float) (n : Nat) (x : Float) : Nat :=
  let i := (((x - first) / denom) * Float.ofNat n).toUInt64.toNat
  let i := if i = n then n - 1 else i
  let i := if x < edges.getD i 0 then i - 1 else i
  if x ≥ edges.getD (i + 1) 0 && i ≠ n - 1 then i + 1 else i

/-- The `n + 1` edges of `histogram` from the first and last edges (as NumPy's `_get_outer_edges`
computes them). `none` where NumPy raises: too many bins for the range. -/
@[expose] def histEdges (first last : Float) (n : Nat) : Option (Array Float) :=
  let edges := (linspace first last (n + 1)).toArray
  if (List.range n).any fun i => edges.getD i 0 ≥ edges.getD (i + 1) 0 then none else some edges

/-- The counts (or weighted counts, by blocks of `65536`) of the bins of the entries `xs` (as
`float64`), keeping only those in `[first, last]`. -/
@[expose] def histCounts (edges : Array Float) (first last denom : Float) (n : Nat) (xs : List Float) :
    Array Nat :=
  let kept := xs.filter fun x => first ≤ x && x ≤ last
  counts (kept.map (histBin edges first denom n)) n

/-- The weighted counts of `histCounts`, summed by blocks of `65536` entries. -/
@[expose] def histWeighted (edges : Array Float) (first last denom : Float) (n : Nat) (xs : List Float)
    (ws : List Float) : Array Float :=
  let ps := xs.zip ws
  let blocks := (List.range ((ps.length + 65535) / 65536)).map fun i =>
    (ps.drop (i * 65536)).take 65536
  blocks.foldl (fun acc blk =>
    let kept := blk.filter fun p => first ≤ p.1 && p.1 ≤ last
    let w := weightedCounts (kept.map fun p => (histBin edges first denom n p.1, p.2)) n
    (Array.range n).map fun i => acc.getD i 0 + w.getD i 0) (Array.replicate n 0)

/-- The first and last edges, and the width, of `histogram` on integer entries: the range if given,
otherwise the smallest and largest entries; equal edges are widened by `0.5`. The width of a range
of integers is their difference, converted to `float64`. -/
@[expose] def histOuterInt (vs : List Int) (range : Option (Float × Float)) : Option (Float × Float × Float) :=
  match range with
  | some (f, l) =>
    if f > l || !(f.isFinite && l.isFinite) then none
    else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f)
  | none =>
    match vs with
    | [] => some (0, 1, 1)
    | v :: rest =>
      let mn := rest.foldl (fun a b => if b < a then b else a) v
      let mx := rest.foldl (fun a b => if a < b then b else a) v
      if mn = mx then some (Float.ofInt mn - 0.5, Float.ofInt mx + 0.5,
        (Float.ofInt mx + 0.5) - (Float.ofInt mn - 0.5))
      else some (Float.ofInt mn, Float.ofInt mx, Float.ofNat (mx - mn).toNat)

/-- The first and last edges, and the width, of `histogram` on `float64` entries. -/
@[expose] def histOuterFloat (a : NDArray Float) (range : Option (Float × Float)) :
    Option (Float × Float × Float) :=
  let fin (f l : Float) : Option (Float × Float × Float) :=
    if !(f.isFinite && l.isFinite) then none
    else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f)
  match range with
  | some (f, l) => if f > l then none else fin f l
  | none =>
    if a.toArray.size = 0 then some (0, 1, 1)
    else do
      let mn ← a.min? none
      let mx ← a.max? none
      fin (mn.toArray.getD 0 0) (mx.toArray.getD 0 0)

/-- NumPy's `histogram(a, n, range)` from the entries as `float64` and the outer edges: the counts
and the edges. -/
@[expose] def histogramOf (xs : List Float) (outer : Float × Float × Float) (n : Nat) :
    Option (NDArray Nat × NDArray Float) := do
  let (first, last, denom) := outer
  let edges ← histEdges first last n
  let c := histCounts edges first last denom n xs
  return (ofArray [c.size] c (by simp), ofArray [edges.size] edges (by simp))

/-- NumPy's `histogram(a, n, range, weights)` with `float64` weights. -/
@[expose] def histogramWeightedOf (xs ws : List Float) (outer : Float × Float × Float) (n : Nat) :
    Option (NDArray Float × NDArray Float) := do
  let (first, last, denom) := outer
  let edges ← histEdges first last n
  let c := histWeighted edges first last denom n xs ws
  return (ofArray [c.size] c (by simp), ofArray [edges.size] edges (by simp))

/-- NumPy's `histogram(a, n, range)` on `float64` entries. `none` where NumPy raises: no bins, an
invalid range, a range that is not finite (also when an entry is NaN or infinite without a range),
or too many bins. -/
@[expose] def histogram? (a : NDArray Float) (n : Nat) (range : Option (Float × Float) := none) :
    Option (NDArray Nat × NDArray Float) := do
  if n = 0 then none
  let outer ← histOuterFloat a range
  histogramOf a.toList outer n

/-- NumPy's `histogram(a, n, range)` on integer entries. -/
@[expose] def histogramInt? [AsType α Float] (a : NDArray α) (toInt : α → Int) (n : Nat)
    (range : Option (Float × Float) := none) : Option (NDArray Nat × NDArray Float) := do
  if n = 0 then none
  let outer ← histOuterInt (a.toList.map toInt) range
  histogramOf (a.toList.map AsType.cast) outer n

end NDArray

end Numeric
