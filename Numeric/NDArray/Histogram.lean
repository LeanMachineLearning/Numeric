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
public import Numeric.NDArray.Histogram.Defs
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
  by comparing `x` with the edges). With weights (`histogramWeighted?`, for `float64` entries), the
  counts are sums in `float64`, by blocks of `65536` entries as in NumPy.

These operations are compositions of specified operations (`ofArray`, `searchsorted`, `linspace`,
`min?`, `max?`) with folds of lists, exposed so that the kernel evaluates them where their
arithmetic reduces: on integers, `bincount?`, and `digitize?` with a conversion to `float64` that
the kernel evaluates. `bincount?`, `bincountWeights?`, `histogram?`, `histogramInt?` and
`histogramWeighted?` are specifications with `@[csimp]` twins (`Numeric.NDArray.Histogram.Impl`),
which read the buffers in place instead of lists of entries. The edges and the bins of `histogram`
are in `Numeric.NDArray.Histogram.Defs`.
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
@[expose] noncomputable def bincount? [AsType α Int64] (x : NDArray α) (minlength : Nat := 0) :
    Option (NDArray Nat) := do
  let vs ← x.binValues?
  let len := bincountLength vs minlength
  return ofArray [len] (counts vs len) (by
    rw [counts, List.size_foldl_eq_size_of_size_eq _ _ (fun _ _ => Array.size_modify ..), Array.size_replicate]; simp)

/-- NumPy's `bincount(x, weights, minlength)`: the weights converted to `float64`. `none` where
NumPy raises, or if the weights do not have the length of `x`. NumPy ignores the weights of an empty
`x` and then returns `bincount? x minlength`, in `int64`. This is the specification; the code is
`bincountWeightsImpl?` (`bincountWeights?_eq_bincountWeightsImpl?`). -/
@[expose] noncomputable def bincountWeights? {β : Type} [Storage β] [AsType α Int64]
    [AsType β Float] (x : NDArray α) (w : NDArray β) (minlength : Nat := 0) : Option (NDArray Float) := do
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
or too many bins. This is the specification; the code is `histogramImpl?`
(`histogram?_eq_histogramImpl?`). -/
@[expose] noncomputable def histogram? (a : NDArray Float) (n : Nat)
    (range : Option (Float × Float) := none) : Option (NDArray Nat × NDArray Float) := do
  if n = 0 then none
  let outer ← histOuterFloat a range
  histogramOf a.toList outer n

/-- NumPy's `histogram(a, n, range)` on integer entries. This is the specification; the code is
`histogramIntImpl?` (`histogramInt?_eq_histogramIntImpl?`). -/
@[expose] noncomputable def histogramInt? [AsType α Float] (a : NDArray α) (toInt : α → Int)
    (n : Nat) (range : Option (Float × Float) := none) : Option (NDArray Nat × NDArray Float) := do
  if n = 0 then none
  let outer ← histOuterInt (a.toList.map toInt) range
  histogramOf (a.toList.map AsType.cast) outer n

/-- NumPy's `histogram(a, n, range, weights)` on `float64` entries with `float64` weights of the
same shape: the sums of the weights of the entries of each bin, by blocks of `65536` entries as in
NumPy (`histogramWeightedOf`). `none` where NumPy raises, as `histogram?`, or for weights of another
shape. This is the specification; the code is `histogramWeightedImpl?`
(`histogramWeighted?_eq_histogramWeightedImpl?`). -/
@[expose] noncomputable def histogramWeighted? (a w : NDArray Float) (n : Nat)
    (range : Option (Float × Float) := none) : Option (NDArray Float × NDArray Float) := do
  if n = 0 then none
  if w.shape ≠ a.shape then none
  let outer ← histOuterFloat a range
  histogramWeightedOf a.toList w.toList outer n

/-- `histogramOf` of the entries of `a`, read as `float64` by `f`, is `histCountsBuf`. -/
theorem histogramOf_map_eq (f : α → Float) (a : NDArray α) (first last denom : Float) (n : Nat) :
    histogramOf (a.toList.map f) (first, last, denom) n =
      match histEdges first last n with
      | none => none
      | some edges =>
        some (⟨[n], histCountsBuf f a edges first last denom n, by
            rw [size_histCountsBuf]; simp⟩,
          ofArray [edges.size] edges (by simp)) := by
  unfold histogramOf
  dsimp only
  cases histEdges first last n with
  | none => rfl
  | some edges =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq, and_true]
    have hc : (histCounts edges first last denom n (a.toList.map f)).size = n := by
      rw [histCounts, counts, List.size_foldl_eq_size_of_size_eq _ _
        (fun _ _ => Array.size_modify ..), Array.size_replicate]
    refine ext_iff'.2 ⟨by simp [hc], ?_⟩
    rw [toArray_ofArray]
    show _ = Storage.toArray (histCountsBuf ..)
    rw [toArray_histCountsBuf]
    rfl

/-- The code of `histogram?` computes `histogram?`. -/
@[csimp] theorem histogram?_eq_histogramImpl? : @histogram? = @histogramImpl? := by
  funext a n range
  unfold histogram? histogramImpl?
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, histOuterFloatImpl_eq]
    cases histOuterFloat a range with
    | none => rfl
    | some o =>
      obtain ⟨first, last, denom⟩ := o
      simp only [Option.bind_eq_bind, Option.bind_some]
      have := histogramOf_map_eq id a first last denom n
      rw [List.map_id] at this
      rw [this]
      cases histEdges first last n <;> rfl

/-- `histWeighted` of the entries and the weights of two arrays of the same size is
`histWeightsBuf`. -/
theorem histWeighted_eq_toArray (a w : NDArray Float) (hw : w.shape.size = a.shape.size)
    (edges : Array Float) (first last denom : Float) (n : Nat) :
    histWeighted edges first last denom n a.toList w.toList =
      Storage.toArray (histWeightsBuf a w hw edges first last denom n) := by
  rw [toArray_histWeightsBuf]
  rfl

/-- The code of `histogramWeighted?` computes `histogramWeighted?`. -/
@[csimp] theorem histogramWeighted?_eq_histogramWeightedImpl? :
    @histogramWeighted? = @histogramWeightedImpl? := by
  funext a w n range
  unfold histogramWeighted? histogramWeightedImpl?
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hs : w.shape = a.shape
    · have hw : w.shape.size = a.shape.size := by rw [hs]
      simp only [hn, ↓reduceIte, hs, ne_eq, not_true_eq_false, ↓reduceDIte, histOuterFloatImpl_eq]
      cases histOuterFloat a range with
      | none => rfl
      | some o =>
        obtain ⟨first, last, denom⟩ := o
        simp only [Option.bind_eq_bind, Option.bind_some]
        unfold histogramWeightedOf
        dsimp only
        cases histEdges first last n with
        | none => rfl
        | some edges =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq, and_true]
          have hc := histWeighted_eq_toArray a w hw edges first last denom n
          refine ext_iff'.2 ⟨?_, ?_⟩
          · simp only [shape_ofArray, hc, ← Storage.size_eq, size_histWeightsBuf]
          · rw [toArray_ofArray, hc]
            rfl
    · simp [hn, hs]

/-- The code of `histogramInt?` computes `histogramInt?`. -/
@[csimp] theorem histogramInt?_eq_histogramIntImpl? : @histogramInt? = @histogramIntImpl? := by
  funext α _ _ a toInt n range
  unfold histogramInt? histogramIntImpl?
  have ho : histOuterInt (if range.isSome then [] else a.toList.map toInt) range =
      histOuterInt (a.toList.map toInt) range := by
    cases range <;> rfl
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, ho]
    cases histOuterInt (a.toList.map toInt) range with
    | none => rfl
    | some o =>
      obtain ⟨first, last, denom⟩ := o
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [histogramOf_map_eq]
      cases histEdges first last n <;> rfl

end NDArray

end Numeric
