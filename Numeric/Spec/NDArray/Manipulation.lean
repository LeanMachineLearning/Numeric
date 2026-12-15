/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation
import all Numeric.NDArray.Manipulation
public import Numeric.Spec.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# Properties of `Numeric.NDArray.Manipulation`

The theorems about the definitions of `Numeric.NDArray.Manipulation`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Manipulation`.
-/

public section


universe u v

namespace Numeric

open Shape

theorem IsPermutation.lt_of_mem {p : List Nat} {n : Nat} (h : IsPermutation p n) {m : Nat}
    (hm : m ∈ p) : m < n :=
  List.mem_range.1 ((List.Perm.mem_iff h).1 hm)

theorem map_getD_range (p : List Nat) : (List.range p.length).map (fun k => p.getD k 0) = p := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : (a.gather t g hg).shape = t := by rfl

@[simp] theorem getElem_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (j : List Nat)
    (hj : InBounds j (a.gather t g hg).shape) : (a.gather t g hg)[j] = a[g j]'(hg j (by simpa using hj)) := by
  simp [gather]

@[simp] theorem shape_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) :
    (a.reshape s h).shape = s := by rfl

theorem getElem_reshape (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) (j : List Nat)
    (hj : InBounds j (a.reshape s h).shape) :
    (a.reshape s h)[j] =
      a[unflattenIndex a.shape (flatIndex s j)]'(inBounds_unflattenIndex (h ▸ flatIndex_lt (by simpa using hj))) := by
  have hj' : InBounds j s := hj
  have hk : flatIndex s j < a.shape.size := h ▸ flatIndex_lt hj'
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [toArray_reshape, shape_reshape, flatIndex_unflattenIndex hk]

@[simp] theorem shape_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    (a.permuteDims p hp).shape = permuteShape a.shape p := by
  unfold permuteDims
  exact shape_gatherCert ..

@[simp] theorem getElem_permuteDims (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim)
    (j : List Nat) (hj : InBounds j (a.permuteDims p hp).shape) :
    (a.permuteDims p hp)[j] =
      a[permuteSource p a.ndim j]'(inBounds_permuteSource hp (by simpa using hj)) :=
  getElem_gatherCert ..

/-- `transpose` reverses the order of the axes. -/
theorem transpose_eq (a : NDArray α) :
    a.transpose = a.permuteDims (List.range a.ndim).reverse (isPermutation_reverse_range _) := by
  rfl

/-- `matrixTranspose` swaps the last two axes. -/
theorem matrixTranspose_eq (a : NDArray α) (h : 2 ≤ a.ndim) :
    a.matrixTranspose h = a.permuteDims (swapLastTwo a.ndim) (isPermutation_swapLastTwo h) := by
  rfl

@[simp] theorem shape_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) :
    (a.expandDims k hk).shape = a.shape.insertIdx k 1 := by
  simp [expandDims]

@[simp] theorem getElem_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.expandDims k hk).shape) :
    (a.expandDims k hk)[j] = a[j.eraseIdx k]'(inBounds_eraseIdx hk (by simpa using hj)) :=
  getElem_gatherCert ..

end NDArray

end Numeric
