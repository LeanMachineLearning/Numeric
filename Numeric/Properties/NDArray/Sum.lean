/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sum
import all Numeric.NDArray.Sum
public import Numeric.Properties.NDArray.Reduce
public import Numeric.Properties.Pairwise
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Sum`

* `shape_sum`, `getElem_sum`: the entry of `sum` at `j` is NumPy's sum of the fiber of `j`
  (`sumRuns`); `sum?_eq`, `isSome_sum?`. `sum_eq_reduceAxes_foldl`: for an associative and
  commutative addition, the sums are left folds.
* With a conversion (`dtype`): `shape_sumMap`, `getElem_sumMap` (the runs summed in pieces of
  `bufferSize` entries), `sumMap?_eq`, `isSome_sumMap?`, and `sumMap_eq_sum_map` when the runs are
  shorter.

The `@[csimp]` theorems `sum_eq_sumImpl` and `sumMap_eq_sumMapImpl` are in `Numeric.NDArray.Sum`.
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

theorem reduceAxesMask_eq (φ : List Bool → NDArray α → β) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (keepdims : Bool) :
    a.reduceAxesMask φ axis keepdims = a.reduce (φ m) m (length_axisMask h) keepdims := by
  unfold reduceAxesMask
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'


theorem sum_eq_reduce [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (keepdims : Bool) :
    a.sum axis keepdims = a.reduce (fun x => sumRuns (runLength m a.shape) (runLength m a.shape)
      x.toList) m (length_axisMask h) keepdims := by
  unfold sum
  rw [reduceAxesMask_eq _ a h]

section SumMap

variable [Add β] [Zero β] [PairwiseSumOps β]

theorem sumMap_eq_reduce (f : α → β) (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sumMap f axis keepdims = a.reduce (fun x => sumRuns (runLength m a.shape) bufferSize
      (x.toList.map f)) m (length_axisMask h) keepdims := by
  unfold sumMap
  rw [reduceAxesMask_eq _ a h]

theorem sumMap?_eq (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sumMap? f axis keepdims = some (a.sumMap f axis keepdims) := by
  unfold sumMap?
  rw [h]

/-- `sumMap?` succeeds exactly when the axes are valid. -/
theorem isSome_sumMap? (f : α → β) (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.sumMap? f axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold sumMap?
  split <;> simp_all

/-- The shape of `sumMap`: that of the reduction along the axes. -/
theorem shape_sumMap (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.sumMap f axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [sumMap_eq_reduce f a h, shape_reduce]

/-- The entry of `sumMap f` at `j`: NumPy's sum with a cast of the entries of the fiber of `j`
converted by `f`: the runs of `runLength m a.shape` entries are cut into pieces of `bufferSize`
entries, summed pairwise, and the sums are added in order to `0`. -/
theorem getElem_sumMap (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sumMap f axis keepdims).shape) :
    (a.sumMap f axis keepdims)[j] = sumRuns (runLength m a.shape) bufferSize
      ((a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_sumMap f a h keepdims ▸ hj))).toList.map f) := by
  rw [getElem_of_eq (sumMap_eq_reduce f a h keepdims), getElem_reduce]


end SumMap

/-- The shape of `sum`: that of the reduction along the axes. -/
theorem shape_sum [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.sum axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [sum_eq_reduce a h, shape_reduce]

/-- The entry of `sum` at `j`: NumPy's sum of the entries of the fiber of `j`. The runs of
`runLength m a.shape` consecutive entries are summed pairwise (`pairwiseSum`), and the sums added in
order to `0`; when `runLength m a.shape ≤ 1`, the entries are added one by one, from `0`. -/
theorem getElem_sum [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sum axis keepdims).shape) :
    (a.sum axis keepdims)[j] = sumRuns (runLength m a.shape) (runLength m a.shape)
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_sum a h keepdims ▸ hj))).toList := by
  rw [getElem_of_eq (sum_eq_reduce a h keepdims), getElem_reduce]

theorem sum?_eq [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sum? axis keepdims = some (a.sum axis keepdims) := by
  unfold sum?
  rw [h]

/-- `sum?` succeeds exactly when the axes are valid. -/
theorem isSome_sum? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.sum? axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold sum?
  split <;> simp_all

/-- For an associative and commutative addition with identity `0`, from which the pairwise sums
start, `sum` reduces each fiber with the sum of its entries from `0`, in row-major order. -/
theorem sum_eq_reduceAxes_foldl [Add α] [Zero α] [PairwiseSumOps α]
    (hassoc : ∀ a b c : α, a + b + c = a + (b + c)) (hcomm : ∀ a b : α, a + b = b + a)
    (hzero : ∀ a : α, 0 + a = a) (hstart : (PairwiseSumOps.start : α) = 0) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.sum axis keepdims = a.reduceAxes (·.foldl (· + ·) 0) axis keepdims := by
  cases h : axisMask a.ndim axis with
  | some m =>
    rw [sum_eq_reduce a h, reduceAxes_eq _ a h]
    congr 1
    funext x
    rw [sumRuns_eq_foldl hassoc hcomm hzero hstart, foldl_eq, Array.foldl_toList]
    rfl
  | none =>
    unfold sum reduceAxesMask reduceAxes
    split
    · rename_i m h'
      rw [h] at h'
      cases h'
    · split
      · rename_i m h'
        rw [h] at h'
        cases h'
      · rfl

/-- `sumMap f` is the sum of the entries converted by `f` when NumPy's buffer holds the runs whole
(`runLength m a.shape ≤ bufferSize`). -/
theorem sumMap_eq_sum_map [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (hL : runLength m a.shape ≤ bufferSize) (keepdims : Bool) :
    a.sumMap f axis keepdims = (a.map f).sum axis keepdims := by
  have h' : axisMask (a.map f).ndim axis = some m := h
  apply NDArray.ext (by rw [shape_sumMap f a h, shape_sum (a.map f) h', shape_map])
  intro j h1 h2
  rw [getElem_sumMap f a h, getElem_sum (a.map f) h']
  simp only [shape_map]
  have hx : ∀ x : NDArray α, (x.map f).toList = x.toList.map f := by
    intro x; simp [toList, toArray_map]
  erw [fiber_map f a m (length_axisMask h)]
  rw [hx]
  generalize List.map f _ = l
  unfold sumRuns
  split
  · rfl
  · rename_i hL'
    have e : (chunks (runLength m a.shape) l).flatMap (chunks bufferSize) =
        (chunks (runLength m a.shape) l).flatMap (chunks (runLength m a.shape)) := by
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro c hc
      have := length_le_of_mem_chunks (by lia) hc
      by_cases hc' : c = []
      · subst hc'; simp
      · rw [chunks_of_length_le hc' (by lia), chunks_of_length_le hc' (by lia)]
    rw [e]

/-- The sum of the entries converted by `f` is the sum of the entries of `a.map f`, converted by
`id`: a conversion before the sum does not change NumPy's order with a cast. -/
theorem sumMap?_eq_sumMap?_map [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.sumMap? f axis keepdims = (a.map f).sumMap? id axis keepdims := by
  cases h : axisMask a.ndim axis with
  | none =>
    have h' : axisMask (a.map f).ndim axis = none := h
    unfold sumMap?
    rw [h, h']
  | some m =>
    have h' : axisMask (a.map f).ndim axis = some m := h
    rw [sumMap?_eq f a h, sumMap?_eq id (a.map f) h', sumMap_eq_reduce f a h,
      sumMap_eq_reduce id (a.map f) h']
    erw [reduce_map _ f a m (length_axisMask h) keepdims]
    congr 2
    funext x
    simp [toList, toArray_map]

end NDArray

end Numeric
