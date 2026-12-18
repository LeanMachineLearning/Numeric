/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Quantile
public import Numeric.Properties.NDArray.Sort
import all Numeric.NDArray.Quantile
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.Quantile`

* `median?`, `quantile?` (and `percentile?`, `percentile?_eq`): when they succeed
  (`isSome_median?_iff`, `isSome_quantile?_iff`), their shapes (`shape_median?`, `shape_quantile?`),
  and their entries: the entry at `j` is `medianSorted` (`quantileSorted`) of the fiber of `j`
  sorted by `List.mergeSort` in NumPy's order (`getElem_median?`, `getElem_quantile?`).
* `nanmedian?`, `nanquantile?` (and `nanpercentile?`): when they succeed (`isSome_nanmedian?_iff`,
  `isSome_nanquantile?_iff`), their shapes, and their entries: those of the sorted non-NaN entries
  of the fiber (`getElem_nanmedian?`, `getElem_nanquantile?`), NaN for an empty array
  (`getElem_nanmedian?_of_empty`, `getElem_nanquantile?_of_empty`).
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α β : Type} [Storage α]

/-- The only lane of a 1-dimensional array is its list of entries. -/
theorem lane_zero_of_shape {b : NDArray α} {n : Nat} (hb : b.shape = [n]) : b.lane 0 [] = b.toList := by
  have hi : InBounds [] (b.shape.eraseIdx 0) := by rw [hb]; trivial
  rw [lane_eq_ofFn b 0 hi]
  apply List.ext_getElem (by simp [hb, toList])
  intro k h1 h2
  simp only [List.getElem_ofFn, List.insertIdx_zero, toList, Array.getElem_toList]
  rw [getElem_eq_toArray]
  congr 1
  simp [hb, flatIndex]

variable [SortOrder α]

/-- `sortedList` is the merge sort of the entries in NumPy's order. -/
theorem sortedList_eq (a : NDArray α) : a.sortedList = a.toList.mergeSort SortOrder.le := by
  have hf : a.flatten.shape = [a.shape.size] := by simp [flatten]
  have h0 : 0 < a.flatten.ndim := by simp [hf, ndim]
  have hs : (a.flatten.sortBy SortOrder.le 0 h0).shape = [a.shape.size] := by
    rw [shape_sortBy, hf]
  unfold sortedList
  rw [← lane_zero_of_shape hs, lane_sortBy _ _ _ _ (by rw [hf]; trivial), lane_zero_of_shape hf]
  simp [toList]

/-- `median?` reduces with the median of each fiber sorted in NumPy's order: by `getElem_reduce`,
its entry at `j` is `medianSorted` of the sorted fiber of `j`. -/
theorem median?_eq [Storage β] [MedianOps α β] (a : NDArray α) {axis : Option (List Int)}
    {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m) :
    a.median? axis keepdims = some (a.reduce (fun f => medianSorted (f.toList.mergeSort SortOrder.le))
      m (length_axisMask h) keepdims) := by
  unfold median?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [sortedList_eq]

/-- `median?` fails on invalid axes: out of range or repeated. -/
theorem median?_eq_none [Storage β] [MedianOps α β] (a : NDArray α) {axis : Option (List Int)}
    {keepdims : Bool} (h : axisMask a.ndim axis = none) :
    (a.median? axis keepdims : Option (NDArray β)) = none := by
  unfold median?
  split
  · rfl
  · rename_i h'; rw [h] at h'; cases h'

/-- `median?` succeeds exactly on valid axes: in range and not repeated. -/
theorem isSome_median?_iff [Storage β] [MedianOps α β] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    (a.median? axis keepdims : Option (NDArray β)).isSome ↔ (axisMask a.ndim axis).isSome := by
  cases h : axisMask a.ndim axis with
  | none => simp [median?_eq_none a h]
  | some m => simp [median?_eq a h]

/-- The shape of `median?`: that of the reduction along the axes. -/
theorem shape_median? [Storage β] [MedianOps α β] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray β} (h : a.median? axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : r.shape = reduceShape m a.shape keepdims := by
  rw [median?_eq a hm] at h
  cases h
  simp

/-- The entry of `median?` at `j` is the median (`medianSorted`) of the fiber of `j`, sorted in
NumPy's order. -/
theorem getElem_median? [Storage β] [MedianOps α β] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray β} (h : a.median? axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = medianSorted ((a.fiber m (length_axisMask hm) (reduceKept m keepdims j)
      (inBounds_reduceKept (by rwa [shape_median? h hm] at hj))).toList.mergeSort SortOrder.le) := by
  have e := h
  rw [median?_eq a hm] at e
  cases e
  rw [getElem_reduce]

/-- `quantile?` at a valid `q`, along axes with entries, reduces with the quantile of each fiber
sorted in NumPy's order. -/
theorem quantile?_eq [Storage β] [QuantileOps α β] (a : NDArray α) {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (hq : validQuantile q = true)
    (h : axisMask a.ndim axis = some m) (hn : Shape.size (reducedShape m a.shape) ≠ 0) :
    a.quantile? q axis keepdims = some (a.reduce
      (fun f => quantileSorted (f.toList.mergeSort SortOrder.le) q) m (length_axisMask h) keepdims) := by
  unfold quantile?
  simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [hn, ↓reduceIte, sortedList_eq]

/-- `quantile?` fails where NumPy raises: an invalid `q`, invalid axes, or no entries along the
axes. -/
theorem quantile?_eq_none [Storage β] [QuantileOps α β] (a : NDArray α) {q : Float}
    {axis : Option (List Int)} {keepdims : Bool}
    (h : validQuantile q = false ∨ axisMask a.ndim axis = none ∨
      ∃ m, axisMask a.ndim axis = some m ∧ Shape.size (reducedShape m a.shape) = 0) :
    (a.quantile? q axis keepdims : Option (NDArray β)) = none := by
  unfold quantile?
  rcases h with hq | h | ⟨m, h, hn⟩
  · simp [hq]
  · split
    · rfl
    · split
      · rfl
      · rename_i h'; rw [h] at h'; cases h'
  · split
    · rfl
    · split
      · rename_i h'; simp [h] at h'
      · rename_i m' h'
        have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
        subst this
        simp [hn]

/-- `quantile?` succeeds exactly at a valid `q` (`0 ≤ q ≤ 1`), on valid axes with entries along
them. -/
theorem isSome_quantile?_iff [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.quantile? q axis keepdims : Option (NDArray β)).isSome ↔ validQuantile q = true ∧
      ∃ m, axisMask a.ndim axis = some m ∧ Shape.size (reducedShape m a.shape) ≠ 0 := by
  by_cases hq : validQuantile q = true
  · cases h : axisMask a.ndim axis with
    | none => simp [quantile?_eq_none a (Or.inr (Or.inl h))]
    | some m =>
      by_cases hn : Shape.size (reducedShape m a.shape) = 0
      · simp [quantile?_eq_none a (Or.inr (Or.inr ⟨m, h, hn⟩)), hn]
      · simp [quantile?_eq a hq h hn, hq, hn]
  · simp [quantile?_eq_none a (Or.inl (by simpa using hq)), hq]

/-- The shape of `quantile?`: that of the reduction along the axes. -/
theorem shape_quantile? [Storage β] [QuantileOps α β] {a : NDArray α} {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray β}
    (h : a.quantile? q axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : r.shape = reduceShape m a.shape keepdims := by
  obtain ⟨hq, m', hm', hn⟩ := (isSome_quantile?_iff a q axis keepdims).1 (by simp [h])
  rw [hm] at hm'
  cases hm'
  rw [quantile?_eq a hq hm hn] at h
  cases h
  simp

/-- The entry of `quantile?` at `j` is the quantile `q` (`quantileSorted`, NumPy's `linear` method) of
the fiber of `j`, sorted in NumPy's order. -/
theorem getElem_quantile? [Storage β] [QuantileOps α β] {a : NDArray α} {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray β}
    (h : a.quantile? q axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = quantileSorted ((a.fiber m (length_axisMask hm) (reduceKept m keepdims j)
      (inBounds_reduceKept (by rwa [shape_quantile? h hm] at hj))).toList.mergeSort SortOrder.le)
      q := by
  obtain ⟨hq, m', hm', hn⟩ := (isSome_quantile?_iff a q axis keepdims).1 (by simp [h])
  rw [hm] at hm'
  cases hm'
  have e := h
  rw [quantile?_eq a hq hm hn] at e
  cases e
  rw [getElem_reduce]

/-- `percentile?` is `quantile?` at `q / 100`. -/
theorem percentile?_eq [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.percentile? q axis keepdims : Option (NDArray β)) = a.quantile? (q / 100) axis keepdims := by
  rfl


/-- `sortedNonNaN` is the merge sort of the entries in NumPy's order, without the NaNs. -/
theorem sortedNonNaN_eq [MedianOps α β] (a : NDArray α) :
    sortedNonNaN (β := β) a =
      (a.toList.mergeSort SortOrder.le).filter fun x => !MedianOps.isNaN (β := β) x := by
  rw [sortedNonNaN, sortedList_eq]

/-- `nanmedian?` of a nonempty array reduces each fiber with the median of its sorted non-NaN
entries: `medianPairSorted` on NumPy's masked path, `medianSorted` otherwise. -/
theorem nanmedian?_eq [Storage β] [MedianOps α β] (a : NDArray α) {axis : Option (List Int)}
    {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m) (hs : a.shape.size ≠ 0) :
    a.nanmedian? axis keepdims = some (a.reduce (fun f =>
      if nanmedianMasked axis m (Shape.size (reducedShape m a.shape)) then
        medianPairSorted (sortedNonNaN (β := β) f)
      else medianSorted (sortedNonNaN (β := β) f)) m (length_axisMask h) keepdims) := by
  unfold nanmedian?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [hs, ↓reduceIte]
    split <;> simp_all

/-- `nanmedian?` of an empty array is NaN everywhere. -/
theorem nanmedian?_empty [Storage β] [MedianOps α β] (a : NDArray α) {axis : Option (List Int)}
    {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m) (hs : a.shape.size = 0) :
    a.nanmedian? axis keepdims = some (full (reduceShape m a.shape keepdims) (MedianOps.nan α)) := by
  unfold nanmedian?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [hs, ↓reduceIte]

/-- `nanquantile?` at a valid `q` of a nonempty array reduces each fiber with the quantile of its
sorted non-NaN entries. -/
theorem nanquantile?_eq [Storage β] [QuantileOps α β] (a : NDArray α) {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (hq : validQuantile q = true)
    (h : axisMask a.ndim axis = some m) (hs : a.shape.size ≠ 0) :
    a.nanquantile? q axis keepdims = some (a.reduce
      (fun f => quantileSorted (sortedNonNaN (β := β) f) q) m (length_axisMask h) keepdims) := by
  unfold nanquantile?
  simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [hs, ↓reduceIte]

/-- `nanpercentile?` is `nanquantile?` at `q / 100`. -/
theorem nanpercentile?_eq [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.nanpercentile? q axis keepdims : Option (NDArray β)) =
      a.nanquantile? (q / 100) axis keepdims := by
  rfl

/-- `nanmedian?` fails on invalid axes: out of range or repeated. -/
theorem nanmedian?_eq_none [Storage β] [MedianOps α β] (a : NDArray α) {axis : Option (List Int)}
    {keepdims : Bool} (h : axisMask a.ndim axis = none) :
    (a.nanmedian? axis keepdims : Option (NDArray β)) = none := by
  unfold nanmedian?
  split
  · rfl
  · rename_i h'; rw [h] at h'; cases h'

/-- `nanmedian?` succeeds exactly on valid axes: in range and not repeated. -/
theorem isSome_nanmedian?_iff [Storage β] [MedianOps α β] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.nanmedian? axis keepdims : Option (NDArray β)).isSome ↔ (axisMask a.ndim axis).isSome := by
  cases h : axisMask a.ndim axis with
  | none => simp [nanmedian?_eq_none a h]
  | some m =>
    by_cases hs : a.shape.size = 0
    · simp [nanmedian?_empty a h hs]
    · simp [nanmedian?_eq a h hs]

/-- The shape of `nanmedian?`: that of the reduction along the axes. -/
theorem shape_nanmedian? [Storage β] [MedianOps α β] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray β} (h : a.nanmedian? axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : r.shape = reduceShape m a.shape keepdims := by
  by_cases hs : a.shape.size = 0
  · rw [nanmedian?_empty a hm hs] at h; cases h; simp
  · rw [nanmedian?_eq a hm hs] at h; cases h; simp

/-- The entry of `nanmedian?` of a nonempty array at `j` is the median of the non-NaN entries of the
fiber of `j`, sorted in NumPy's order (`medianPairSorted` on NumPy's masked path, `medianSorted`
otherwise); both give NaN when there are none. -/
theorem getElem_nanmedian? [Storage β] [MedianOps α β] {a : NDArray α} {axis : Option (List Int)}
    {keepdims : Bool} {r : NDArray β} (h : a.nanmedian? axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (hs : a.shape.size ≠ 0) (j : List Nat)
    (hj : InBounds j r.shape) :
    r[j] = if nanmedianMasked axis m (Shape.size (reducedShape m a.shape)) then
        medianPairSorted (sortedNonNaN (β := β) (a.fiber m (length_axisMask hm)
          (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_nanmedian? h hm] at hj))))
      else medianSorted (sortedNonNaN (β := β) (a.fiber m (length_axisMask hm)
          (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_nanmedian? h hm] at hj)))) := by
  have e := h
  rw [nanmedian?_eq a hm hs] at e
  cases e
  rw [getElem_reduce]

/-- The entries of `nanmedian?` of an empty array are NaN. -/
theorem getElem_nanmedian?_of_empty [Storage β] [MedianOps α β] {a : NDArray α}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray β}
    (h : a.nanmedian? axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (hs : a.shape.size = 0) (j : List Nat)
    (hj : InBounds j r.shape) : r[j] = MedianOps.nan α := by
  have e := h
  rw [nanmedian?_empty a hm hs] at e
  cases e
  rw [getElem_full]

/-- `nanquantile?` of an empty array, at a valid `q`, is NaN everywhere. -/
theorem nanquantile?_empty [Storage β] [QuantileOps α β] (a : NDArray α) {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (hq : validQuantile q = true)
    (h : axisMask a.ndim axis = some m) (hs : a.shape.size = 0) :
    a.nanquantile? q axis keepdims =
      some (full (reduceShape m a.shape keepdims) (MedianOps.nan (β := β) α)) := by
  unfold nanquantile?
  simp only [hq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    simp only [hs, ↓reduceIte]

/-- `nanquantile?` fails where NumPy raises: an invalid `q` or invalid axes. -/
theorem nanquantile?_eq_none [Storage β] [QuantileOps α β] (a : NDArray α) {q : Float}
    {axis : Option (List Int)} {keepdims : Bool}
    (h : validQuantile q = false ∨ axisMask a.ndim axis = none) :
    (a.nanquantile? q axis keepdims : Option (NDArray β)) = none := by
  unfold nanquantile?
  rcases h with hq | h
  · simp [hq]
  · split
    · rfl
    · split
      · rfl
      · rename_i h'; rw [h] at h'; cases h'

/-- `nanquantile?` succeeds exactly at a valid `q` (`0 ≤ q ≤ 1`) on valid axes. -/
theorem isSome_nanquantile?_iff [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.nanquantile? q axis keepdims : Option (NDArray β)).isSome ↔
      validQuantile q = true ∧ (axisMask a.ndim axis).isSome := by
  by_cases hq : validQuantile q = true
  · cases h : axisMask a.ndim axis with
    | none => simp [nanquantile?_eq_none a (Or.inr h)]
    | some m =>
      by_cases hs : a.shape.size = 0
      · simp [nanquantile?_empty a hq h hs, hq]
      · simp [nanquantile?_eq a hq h hs, hq]
  · simp [nanquantile?_eq_none a (Or.inl (by simpa using hq)), hq]

/-- The shape of `nanquantile?`: that of the reduction along the axes. -/
theorem shape_nanquantile? [Storage β] [QuantileOps α β] {a : NDArray α} {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray β}
    (h : a.nanquantile? q axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : r.shape = reduceShape m a.shape keepdims := by
  have hq := ((isSome_nanquantile?_iff a q axis keepdims).1 (by simp [h])).1
  by_cases hs : a.shape.size = 0
  · rw [nanquantile?_empty a hq hm hs] at h; cases h; simp
  · rw [nanquantile?_eq a hq hm hs] at h; cases h; simp

/-- The entry of `nanquantile?` of a nonempty array at `j` is the quantile `q` (`quantileSorted`) of
the non-NaN entries of the fiber of `j`, sorted in NumPy's order; NaN when there are none. -/
theorem getElem_nanquantile? [Storage β] [QuantileOps α β] {a : NDArray α} {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray β}
    (h : a.nanquantile? q axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (hs : a.shape.size ≠ 0) (j : List Nat)
    (hj : InBounds j r.shape) :
    r[j] = quantileSorted (sortedNonNaN (β := β) (a.fiber m (length_axisMask hm)
      (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_nanquantile? h hm] at hj)))) q := by
  have hq := ((isSome_nanquantile?_iff a q axis keepdims).1 (by simp [h])).1
  have e := h
  rw [nanquantile?_eq a hq hm hs] at e
  cases e
  rw [getElem_reduce]

/-- The entries of `nanquantile?` of an empty array are NaN. -/
theorem getElem_nanquantile?_of_empty [Storage β] [QuantileOps α β] {a : NDArray α} {q : Float}
    {axis : Option (List Int)} {keepdims : Bool} {r : NDArray β}
    (h : a.nanquantile? q axis keepdims = some r) {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (hs : a.shape.size = 0) (j : List Nat)
    (hj : InBounds j r.shape) : r[j] = MedianOps.nan (β := β) α := by
  have hq := ((isSome_nanquantile?_iff a q axis keepdims).1 (by simp [h])).1
  have e := h
  rw [nanquantile?_empty a hq hm hs] at e
  cases e
  rw [getElem_full]

end NDArray

end Numeric
