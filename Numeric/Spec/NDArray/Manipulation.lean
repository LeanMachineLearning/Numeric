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

/-- The parts of a multi-index of `s₁ ++ (s₂ ++ s₃)`. -/
theorem InBounds.parts {s₁ s₂ s₃ : Shape} {j : List Nat} (hj : InBounds j (s₁ ++ (s₂ ++ s₃))) :
    InBounds (j.take s₁.length) s₁ ∧ InBounds ((j.drop s₁.length).take s₂.length) s₂ ∧
      InBounds (j.drop (s₁.length + s₂.length)) s₃ ∧
      j = j.take s₁.length ++ ((j.drop s₁.length).take s₂.length ++
        j.drop (s₁.length + s₂.length)) := by
  have hl := hj.length_eq
  simp only [List.length_append] at hl
  have e : j = j.take s₁.length ++ ((j.drop s₁.length).take s₂.length ++
      j.drop (s₁.length + s₂.length)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hj' := hj
  rw [e] at hj'
  have h1 : (j.take s₁.length).length = s₁.length := by simp; lia
  have h2 : ((j.drop s₁.length).take s₂.length).length = s₂.length := by simp; lia
  have hr := hj'.append_right h1
  exact ⟨hj'.append_left h1, hr.append_left h2, hr.append_right h2, e⟩

/-- The row-major position of a multi-index of `s₁ ++ (s₂ ++ s₃)`, from those of its parts. -/
theorem flatIndex_parts {s₁ s₂ s₃ : Shape} {j₁ j₂ j₃ : List Nat} (h₁ : j₁.length = s₁.length)
    (h₂ : j₂.length = s₂.length) :
    flatIndex (s₁ ++ (s₂ ++ s₃)) (j₁ ++ (j₂ ++ j₃)) =
      (flatIndex s₁ j₁ * Shape.size s₂ + flatIndex s₂ j₂) * Shape.size s₃ + flatIndex s₃ j₃ := by
  rw [flatIndex_append h₁, flatIndex_append h₂, size_append, Nat.add_mul, Nat.mul_assoc,
    Nat.add_assoc]

/-- The row-major position of `j₁ ++ x :: j₃` in `s`, with `j₁` of length `k`. -/
theorem flatIndex_take_cons_drop {s : Shape} {k : Nat} (hk : k < s.length) {j₁ j₃ : List Nat}
    (h₁ : j₁.length = k) {x : Nat} :
    flatIndex s (j₁ ++ x :: j₃) = flatIndex (s.take k) j₁ * (s[k] * size (s.drop (k + 1))) +
      x * size (s.drop (k + 1)) + flatIndex (s.drop (k + 1)) j₃ := by
  have hl : (s.take k).length = k := by simp; lia
  conv => lhs; rw [← take_append_getElem_cons_drop s hk]
  rw [flatIndex_append (by rw [h₁, hl]), flatIndex_cons_cons, size_cons, Nat.add_assoc]

theorem gatherAxis_mid_lt {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1)))
    (hk : k < s.length) {j : List Nat} (hj : InBounds j t) :
    flatIndex mid ((j.drop k).take mid.length) < mid.size := by
  rw [ht] at hj
  have hk' : (s.take k).length = k := by simp; lia
  have := hj.parts.2.1
  rw [hk'] at this
  exact flatIndex_lt this

theorem gatherAxis_inBounds {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1)))
    (hk : k < s.length) {j : List Nat} (hj : InBounds j t) {x : Nat} (hx : x < s[k]) :
    InBounds (j.take k ++ x :: j.drop (k + mid.length)) s := by
  rw [ht] at hj
  have hk' : (s.take k).length = k := by simp; lia
  obtain ⟨h1, -, h3, -⟩ := hj.parts
  rw [hk'] at h1 h3
  conv => rhs; rw [← take_append_getElem_cons_drop s hk]
  exact inBounds_append h1 ⟨hx, h3⟩

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) : (a.gather t g hg).shape = t := by rfl

@[simp] theorem getElem_gather (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (j : List Nat)
    (hj : InBounds j (a.gather t g hg).shape) : (a.gather t g hg)[j] = a[g j]'(hg j (by simpa using hj)) := by
  simp [gather]

@[simp] theorem shape_gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) :
    (a.gatherMid t P M B S ht hS off).shape = t := by rfl

/-- Entry `(p * M + i) * B + b` of `gatherMid` is the entry of `a` at `p * S + off i + b`. -/
theorem getElem_toArray_gatherMid (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) {p i b : Nat} (hp : p < P) (hi : i < M)
    (hb : b < B) (h : (p * M + i) * B + b < (a.gatherMid t P M B S ht hS off).toArray.size) :
    (a.gatherMid t P M B S ht hS off).toArray[(p * M + i) * B + b] =
      a.toArray[p * S + (off i hi).1 + b]'(by
        rw [size_toArray]; have := slab_bound hS hp (off i hi).2; lia) :=
  Storage.getElem_toArray_gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off hp hi hb h

@[simp] theorem shape_gatherAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) :
    (a.gatherAxis k hk mid t ht σ).shape = t := by
  unfold gatherAxis gatherAxisAux
  split <;> rfl

/-- The entry of `gatherAxis` at `j₁ ++ j₂ ++ j₃` is the entry of `a` at
`j₁ ++ σ (flatIndex mid j₂) :: j₃`. -/
theorem getElem_gatherAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) (j : List Nat)
    (hj : InBounds j (a.gatherAxis k hk mid t ht σ).shape) :
    (a.gatherAxis k hk mid t ht σ)[j] =
      a[j.take k ++ (σ (flatIndex mid ((j.drop k).take mid.length))
        (gatherAxis_mid_lt ht hk (by simpa using hj))).1 :: j.drop (k + mid.length)]'(
        gatherAxis_inBounds ht hk (by simpa using hj) (σ _ _).2) := by
  have hj' : InBounds j t := by simpa using hj
  have hk' : (a.shape.take k).length = k := by simp only [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hjt := hj'
  rw [ht] at hjt
  obtain ⟨h1, h2, h3, e⟩ := hjt.parts
  rw [hk'] at h1 h2 h3 e
  rw [getElem_eq_toArray, getElem_eq_toArray]
  have hflat : flatIndex (a.gatherAxis k hk mid t ht σ).shape j =
      (flatIndex (a.shape.take k) (j.take k) * mid.size + flatIndex mid ((j.drop k).take mid.length))
        * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + mid.length)) := by
    rw [shape_gatherAxis, ht]
    conv => lhs; rw [e]
    exact flatIndex_parts (by rw [h1.length_eq]) h2.length_eq
  simp only [hflat, flatIndex_take_cons_drop hk (h1.length_eq.trans hk')]
  unfold gatherAxis gatherAxisAux
  split
  · rw [getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
  · rw [getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (flatIndex_lt h1) (gatherAxis_mid_lt ht hk hj')
      (flatIndex_lt h3)]
    simp only [Array.getElem_ofFn]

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
    (a.expandDims k hk).shape = a.shape.insertIdx k 1 := by rfl

/-- Removing a coordinate `0` along an axis of length `1` keeps the row-major position. -/
theorem flatIndex_eraseIdx {s : Shape} {k : Nat} (hk : k ≤ s.length) {j : List Nat}
    (hj : InBounds j (s.insertIdx k 1)) : flatIndex s (j.eraseIdx k) = flatIndex (s.insertIdx k 1) j := by
  rw [insertIdx_eq_take_cons_drop hk] at hj ⊢
  have hl : (j.take k).length = (s.take k).length := by
    have := hj.length_eq
    simp at this ⊢
    lia
  have hjk : k < j.length := by
    have := hj.length_eq
    simp at this
    lia
  have hsplit : j = j.take k ++ j[k] :: j.drop (k + 1) := (take_append_getElem_cons_drop j hjk).symm
  have hj' := hj
  rw [hsplit] at hj'
  have h0 : j[k] = 0 := by have := (hj'.append_right hl).1; lia
  rw [List.eraseIdx_eq_take_drop_succ]
  conv => rhs; rw [hsplit]
  conv => lhs; rw [← List.take_append_drop k s]
  rw [flatIndex_append hl, flatIndex_append hl, flatIndex_cons_cons, h0, size_cons]
  simp

@[simp] theorem getElem_expandDims (a : NDArray α) (k : Nat) (hk : k ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.expandDims k hk).shape) :
    (a.expandDims k hk)[j] = a[j.eraseIdx k]'(inBounds_eraseIdx hk (by simpa using hj)) := by
  have hj' : InBounds j (a.shape.insertIdx k 1) := hj
  rw [getElem_of_eq (show a.expandDims k hk = a.reshape (a.shape.insertIdx k 1)
    (size_insertIdx_one hk) from rfl), getElem_reshape]
  refine getElem_congr ?_ _
  rw [← flatIndex_eraseIdx hk hj', unflattenIndex_flatIndex (inBounds_eraseIdx hk hj')]

end NDArray

end Numeric
