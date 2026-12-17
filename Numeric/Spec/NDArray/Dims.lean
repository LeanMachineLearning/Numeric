/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Dims
import all Numeric.NDArray.Dims
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Dims`

The theorems about the definitions of `Numeric.NDArray.Dims`: the `atleast` functions and `ravel`
reshape (same entries in the same order), `swapaxes` exchanges two coordinates of the multi-index,
and the stacking functions are `concat?` of the reshaped arrays.
-/

public section

universe u

namespace Numeric

open Shape

theorem idxOf_swapPerm {n i j m : Nat} (hi : i < n) (hj : j < n) (hm : m < n) :
    (swapPerm n i j).idxOf m = swapIndex i j m := by
  have hl : swapIndex i j m < (swapPerm n i j).length := by
    simp only [swapPerm, List.length_map, List.length_range]
    exact swapIndex_lt hi hj hm
  have he : (swapPerm n i j)[swapIndex i j m] = m := by
    simp [swapPerm]
  conv => lhs; rw [← he]
  exact (nodup_swapPerm n i j).idxOf_getElem _ hl

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_atleast1d (a : NDArray α) : a.atleast1d.shape = atleast1dShape a.shape := by rfl
@[simp] theorem shape_atleast2d (a : NDArray α) : a.atleast2d.shape = atleast2dShape a.shape := by rfl
@[simp] theorem shape_atleast3d (a : NDArray α) : a.atleast3d.shape = atleast3dShape a.shape := by rfl
@[simp] theorem shape_ravel (a : NDArray α) : a.ravel.shape = [a.shape.size] := by rfl

/-- The `atleast` functions and `ravel` keep the entries in row-major order. -/
@[simp] theorem toArray_atleast1d (a : NDArray α) : a.atleast1d.toArray = a.toArray := by rfl
@[simp] theorem toArray_atleast2d (a : NDArray α) : a.atleast2d.toArray = a.toArray := by rfl
@[simp] theorem toArray_atleast3d (a : NDArray α) : a.atleast3d.toArray = a.toArray := by rfl
@[simp] theorem toArray_ravel (a : NDArray α) : a.ravel.toArray = a.toArray := by rfl

/-- An array with at least the required number of axes is unchanged. -/
theorem atleast1d_of_ne_nil (a : NDArray α) (h : a.shape ≠ []) : a.atleast1d.shape = a.shape := by
  rw [shape_atleast1d]
  cases hs : a.shape with
  | nil => exact absurd hs h
  | cons _ _ => rfl

/-- Axis `m` of `swapaxes` is axis `swapIndex i j m` of `a`. -/
@[simp] theorem shape_swapaxes (a : NDArray α) (i j : Nat) (hi : i < a.ndim) (hj : j < a.ndim) :
    (a.swapaxes i j hi hj).shape = (List.range a.ndim).map fun m => a.shape.getD (swapIndex i j m) 0 := by
  simp [swapaxes, permuteShape, swapPerm]

/-- The entry of `swapaxes` at `k` is the entry of `a` at `k` with coordinates `i` and `j`
exchanged. -/
theorem getElem_swapaxes (a : NDArray α) (i j : Nat) (hi : i < a.ndim) (hj : j < a.ndim)
    (k : List Nat) (hk : InBounds k (a.swapaxes i j hi hj).shape) :
    (a.swapaxes i j hi hj)[k] =
      a[(List.range a.ndim).map fun m => k.getD (swapIndex i j m) 0]'(by
        have h := inBounds_permuteSource (isPermutation_swapPerm hi hj) (j := k) (by
          simpa [swapaxes, ndim] using hk)
        have he : permuteSource (swapPerm a.ndim i j) a.shape.length k =
            (List.range a.ndim).map fun m => k.getD (swapIndex i j m) 0 := by
          apply List.map_congr_left
          intro m hm
          rw [idxOf_swapPerm hi hj (List.mem_range.mp hm)]
        rw [← he]; exact h) := by
  have e : a.swapaxes i j hi hj = a.permuteDims (swapPerm a.ndim i j) (isPermutation_swapPerm hi hj) :=
    by rfl
  rw [getElem_of_eq e, getElem_permuteDims]
  apply getElem_congr
  apply List.map_congr_left
  intro m hm
  rw [idxOf_swapPerm hi hj (List.mem_range.mp hm)]

theorem swapaxes?_eq (a : NDArray α) {axis1 axis2 : Int} {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j) :
    a.swapaxes? axis1 axis2 =
      some (a.swapaxes i j (normalizeAxis_lt h1) (normalizeAxis_lt h2)) := by
  unfold swapaxes?
  split
  · rename_i i' j' h1' h2'
    rw [h1] at h1'; rw [h2] at h2'
    cases h1'; cases h2'
    rfl
  · rename_i hne
    exact absurd h2 (hne i j h1)

theorem swapaxes?_eq_none (a : NDArray α) {axis1 axis2 : Int}
    (h : normalizeAxis a.ndim axis1 = none ∨ normalizeAxis a.ndim axis2 = none) :
    a.swapaxes? axis1 axis2 = none := by
  unfold swapaxes?
  split
  · rename_i h1 h2
    rcases h with h | h
    · rw [h] at h1; cases h1
    · rw [h] at h2; cases h2
  · rfl

/-- `vstack` is the concatenation of the arrays made at least 2-dimensional along the first axis. -/
theorem vstack?_eq (as : List (NDArray α)) : vstack? as = concat? (as.map atleast2d) (some 0) := by rfl

/-- `dstack` is the concatenation of the arrays made at least 3-dimensional along the third axis. -/
theorem dstack?_eq (as : List (NDArray α)) : dstack? as = concat? (as.map atleast3d) (some 2) := by rfl

/-- `hstack` concatenates along the first axis if the arrays are 1-dimensional, along the second
otherwise. -/
theorem hstack?_cons (a : NDArray α) (as : List (NDArray α)) :
    hstack? (a :: as) =
      concat? ((a :: as).map atleast1d) (some (if a.atleast1d.ndim = 1 then 0 else 1)) := by
  rfl

theorem hstack?_nil : hstack? ([] : List (NDArray α)) = none := by rfl

/-- `column_stack` concatenates along the second axis, 0- and 1-dimensional arrays as columns. -/
theorem columnStack?_eq (as : List (NDArray α)) :
    columnStack? as = concat? (as.map fun a => a.reshape (columnShape a.shape) (by simp)) (some 1) := by
  rfl

end NDArray

end Numeric
