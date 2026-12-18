/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.NDArray.Statistics
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Axes: `atleast_1d`, `atleast_2d`, `atleast_3d`, `ravel`, `swapaxes`, and stacking

* `atLeast1d` (in `Numeric.NDArray.Statistics`), `atLeast2d` and `atLeast3d` reshape an array with too few axes as NumPy does: a
  0-dimensional array becomes `[1]`, `[1, 1]` or `[1, 1, 1]`, a 1-dimensional array of length `n`
  becomes `[1, n]` or `[1, n, 1]`, and a 2-dimensional one `[m, n, 1]`. They share the buffer.
* `ravel` is `flatten`.
* `swapaxes` exchanges two axes: `permuteDims` with `swapPerm`.
* `vstack?`, `hstack?`, `dstack?` and `columnStack?` are NumPy's concatenations of the arrays made
  2- or 3-dimensional; their properties are those of `concat?`.
-/

public section

universe u

namespace Numeric

open Shape

/-- NumPy's `atleast_1d` on shapes. -/
@[expose] def atLeast1dShape : Shape → Shape
  | [] => [1]
  | s => s

/-- NumPy's `atleast_2d` on shapes. -/
@[expose] def atLeast2dShape : Shape → Shape
  | [] => [1, 1]
  | [n] => [1, n]
  | s => s

/-- NumPy's `atleast_3d` on shapes. -/
@[expose] def atLeast3dShape : Shape → Shape
  | [] => [1, 1, 1]
  | [n] => [1, n, 1]
  | [m, n] => [m, n, 1]
  | s => s

/-- The shapes of `column_stack`: a 0-dimensional array becomes `[1, 1]`, a 1-dimensional array of
length `n` a column `[n, 1]`. -/
@[expose] def columnShape : Shape → Shape
  | [] => [1, 1]
  | [n] => [n, 1]
  | s => s

@[simp] theorem size_atLeast1dShape (s : Shape) : size (atLeast1dShape s) = size s := by
  unfold atLeast1dShape; split <;> simp

@[simp] theorem size_atLeast2dShape (s : Shape) : size (atLeast2dShape s) = size s := by
  unfold atLeast2dShape; split <;> simp

@[simp] theorem size_atLeast3dShape (s : Shape) : size (atLeast3dShape s) = size s := by
  unfold atLeast3dShape; split <;> simp [Nat.mul_comm]

@[simp] theorem size_columnShape (s : Shape) : size (columnShape s) = size s := by
  unfold columnShape; split <;> simp

/-- The exchange of `i` and `j`. -/
@[expose] def swapIndex (i j k : Nat) : Nat := if k = i then j else if k = j then i else k

@[simp] theorem swapIndex_swapIndex (i j k : Nat) : swapIndex i j (swapIndex i j k) = k := by
  unfold swapIndex; split <;> (try split) <;> (try split) <;> lia

theorem swapIndex_lt {n i j k : Nat} (hi : i < n) (hj : j < n) (hk : k < n) :
    swapIndex i j k < n := by
  unfold swapIndex; split <;> (try split) <;> lia

/-- The permutation of `n` axes that exchanges `i` and `j`. -/
@[expose] def swapPerm (n i j : Nat) : List Nat := (List.range n).map (swapIndex i j)

theorem nodup_swapPerm (n i j : Nat) : (swapPerm n i j).Nodup :=
  List.Pairwise.map _ (fun a b hab heq => hab (by
    rw [← swapIndex_swapIndex i j a, heq, swapIndex_swapIndex])) List.nodup_range

theorem isPermutation_swapPerm {n i j : Nat} (hi : i < n) (hj : j < n) :
    IsPermutation (swapPerm n i j) n := by
  unfold IsPermutation
  rw [List.perm_ext_iff_of_nodup (nodup_swapPerm n i j) List.nodup_range]
  intro x
  simp only [swapPerm, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact swapIndex_lt hi hj hk
  · intro hx
    exact ⟨swapIndex i j x, swapIndex_lt hi hj hx, swapIndex_swapIndex i j x⟩

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `atleast_2d`. -/
@[expose] def atLeast2d (a : NDArray α) : NDArray α := a.reshape (atLeast2dShape a.shape) (by simp)

/-- NumPy's `atleast_3d`. -/
@[expose] def atLeast3d (a : NDArray α) : NDArray α := a.reshape (atLeast3dShape a.shape) (by simp)

/-- NumPy's `ravel`: the entries in row-major order, as a 1-dimensional array. -/
@[expose] def ravel (a : NDArray α) : NDArray α := a.flatten

/-- The axes `i` and `j` of `a` exchanged. -/
@[expose] def swapaxes (a : NDArray α) (i j : Nat) (hi : i < a.ndim) (hj : j < a.ndim) :
    NDArray α :=
  a.permuteDims (swapPerm a.ndim i j) (isPermutation_swapPerm hi hj)

/-- NumPy's `swapaxes`: the axes `axis1` and `axis2` exchanged (negative axes count from the end).
`none` for invalid axes. -/
@[expose] def swapaxes? (a : NDArray α) (axis1 axis2 : Int) : Option (NDArray α) :=
  match h1 : normalizeAxis a.ndim axis1, h2 : normalizeAxis a.ndim axis2 with
  | some i, some j => some (a.swapaxes i j (normalizeAxis_lt h1) (normalizeAxis_lt h2))
  | _, _ => none

/-- NumPy's `vstack`: the arrays made at least 2-dimensional, concatenated along the first axis. -/
@[expose] def vstack? (as : List (NDArray α)) : Option (NDArray α) :=
  concat? (as.map atLeast2d) (some 0)

/-- NumPy's `hstack`: the arrays made at least 1-dimensional, concatenated along the first axis if
they are 1-dimensional and along the second otherwise. -/
@[expose] def hstack? (as : List (NDArray α)) : Option (NDArray α) :=
  match as.map atLeast1d with
  | [] => none
  | b :: bs => concat? (b :: bs) (some (if b.ndim = 1 then 0 else 1))

/-- NumPy's `dstack`: the arrays made at least 3-dimensional, concatenated along the third axis. -/
@[expose] def dstack? (as : List (NDArray α)) : Option (NDArray α) :=
  concat? (as.map atLeast3d) (some 2)

/-- NumPy's `column_stack`: 0- and 1-dimensional arrays as columns, then concatenated along the
second axis. -/
@[expose] def columnStack? (as : List (NDArray α)) : Option (NDArray α) :=
  concat? (as.map fun a => a.reshape (columnShape a.shape) (by simp)) (some 1)

end NDArray

end Numeric
