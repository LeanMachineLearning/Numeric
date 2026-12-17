/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Quantile
public import Numeric.Spec.NDArray.Sort
import all Numeric.NDArray.Quantile
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.Quantile`

The entry of `median?` (`quantile?`) at `j` is `medianSorted` (`quantileSorted`) of the fiber of `j`
sorted by `List.mergeSort` in NumPy's order: `getElem_median?`, `getElem_quantile?`.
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

theorem median?_eq_none [Storage β] [MedianOps α β] (a : NDArray α) {axis : Option (List Int)}
    {keepdims : Bool} (h : axisMask a.ndim axis = none) :
    (a.median? axis keepdims : Option (NDArray β)) = none := by
  unfold median?
  split
  · rfl
  · rename_i h'; rw [h] at h'; cases h'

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

theorem nanpercentile?_eq [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.nanpercentile? q axis keepdims : Option (NDArray β)) =
      a.nanquantile? (q / 100) axis keepdims := by
  rfl

end NDArray

end Numeric
