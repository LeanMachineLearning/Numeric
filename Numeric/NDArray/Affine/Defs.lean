/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Basic
public import Numeric.Properties.NDArray.Basic

/-!
# Affine index maps

The definitions that the specification of affine gathers (`Numeric.NDArray.Affine`) and their code
(`Numeric.NDArray.Affine.Impl`) share: the dot product `dot j st` of a multi-index with strides, the
row-major strides `cstrides` (`flatIndex_eq_dot`: row-major positions are such dot products), and the
validity `AffineValid` of an affine index map. `affineValid_of_cert` derives it from an affine
certificate: the row-major position of the source entry of `j` is `o + dot j st`.
-/

@[expose] public section

namespace Numeric

open Shape

/-- `dot j st = j₀ * st₀ + j₁ * st₁ + ⋯`, over the common length of `j` and `st`. -/
def dot : List Nat → List Int → Int
  | j :: js, s :: ss => (j : Int) * s + dot js ss
  | _, _ => 0

@[simp] theorem dot_nil_left (st : List Int) : dot [] st = 0 := by cases st <;> rfl

@[simp] theorem dot_nil_right (j : List Nat) : dot j [] = 0 := by cases j <;> rfl

@[simp] theorem dot_cons_cons (j : Nat) (js : List Nat) (s : Int) (ss : List Int) :
    dot (j :: js) (s :: ss) = (j : Int) * s + dot js ss := rfl

theorem dot_append {j j' : List Nat} {st st' : List Int} (h : j.length = st.length) :
    dot (j ++ j') (st ++ st') = dot j st + dot j' st' := by
  induction j generalizing st with
  | nil => cases st <;> simp_all
  | cons x j ih =>
    cases st with
    | nil => simp at h
    | cons s st =>
      simp only [List.cons_append, dot_cons_cons]
      rw [ih (by simpa using h)]
      lia

/-- The row-major strides of a shape: the stride of an axis is the number of entries of the axes
after it. -/
def cstrides : Shape → List Int
  | [] => []
  | _ :: s => (size s : Int) :: cstrides s

@[simp] theorem length_cstrides (s : Shape) : (cstrides s).length = s.length := by
  induction s <;> simp_all [cstrides]

/-- The row-major position of a multi-index is its dot product with the row-major strides. -/
theorem flatIndex_eq_dot (s : Shape) (i : List Nat) : (flatIndex s i : Int) = dot i (cstrides s) := by
  induction s generalizing i with
  | nil => simp [cstrides]
  | cons n s ih =>
    cases i with
    | nil => simp [cstrides]
    | cons x i =>
      simp only [flatIndex_cons_cons, cstrides, dot_cons_cons, ← ih]
      push_cast
      rfl

/-- The row-major position in `t ++ [L]` of the multi-index `j ++ [l]`. -/
theorem flatIndex_append_singleton {t : Shape} {L : Nat} {j : List Nat} {l : Nat}
    (hj : j.length = t.length) : flatIndex (t ++ [L]) (j ++ [l]) = flatIndex t j * L + l := by
  induction t generalizing j with
  | nil => cases j <;> simp_all [flatIndex]
  | cons n t ih =>
    cases j with
    | nil => simp at hj
    | cons x j =>
      simp only [List.cons_append, flatIndex_cons_cons, ih (by simpa using hj), size_append, size_cons,
        size_nil, Nat.mul_one]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem eq_dropLast_append_getLast {t : Shape} (h : t ≠ []) : t = t.dropLast ++ [t.getLast h] :=
  (List.dropLast_concat_getLast h).symm

theorem inBounds_dropLast_append {t : Shape} {j : List Nat} (h : t ≠ []) (hj : InBounds j t) :
    InBounds j.dropLast t.dropLast ∧ j.getLast?.getD 0 < t.getLast h ∧
      j = j.dropLast ++ [j.getLast?.getD 0] := by
  have hl := hj.length_eq
  have hj0 : j ≠ [] := by rintro rfl; simp at hl; exact h (List.eq_nil_of_length_eq_zero hl.symm)
  have hjsplit : j = j.dropLast ++ [j.getLast?.getD 0] := by
    rw [List.getLast?_eq_some_getLast hj0, Option.getD_some]
    exact (List.dropLast_concat_getLast hj0).symm
  have ht := eq_dropLast_append_getLast h
  have hj' := hj
  rw [hjsplit, ht] at hj'
  have hlen : j.dropLast.length = t.dropLast.length := by simp [hl]
  exact ⟨hj'.append_left hlen, (hj'.append_right hlen).1, hjsplit⟩

namespace NDArray

universe u

variable {α : Type u} [Storage α]

/-- The validity of an affine index map from the shape `t` to the entries of `a`. -/
def AffineValid (a : NDArray α) (t : Shape) (o : Int) (st : List Int) : Prop :=
  ∀ j, InBounds j t → 0 ≤ o + dot j st ∧ o + dot j st < a.shape.size

theorem AffineValid.pos {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (h : AffineValid a t o st) {j : List Nat} (hj : InBounds j t) :
    (o + dot j st).toNat < Storage.size a.buf := by
  have := h j hj
  rw [a.size_buf]
  lia

theorem AffineValid.toNat_lt {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (h : AffineValid a t o st) {j : List Nat} (hj : InBounds j t) :
    (o + dot j st).toNat < a.toArray.size := by
  have := h j hj
  rw [size_toArray]
  lia

theorem affineValid_of_cert (a : NDArray α) {t : Shape} {o : Int} {st : List Int}
    {g : List Nat → List Nat} (hg : ∀ j, InBounds j t → InBounds (g j) a.shape)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) :
    AffineValid a t o st := by
  intro j hj
  rw [← hcert j hj]
  have := flatIndex_lt (hg j hj)
  lia

end NDArray

theorem dot_replicate_zero (j : List Nat) (k : Nat) : dot j (List.replicate k 0) = 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih => cases j <;> simp_all [List.replicate]

theorem dot_eq_of_length {j : List Nat} {st : List Int} (k : Nat) (h : k ≤ j.length) :
    dot j (List.replicate k 0 ++ st) = dot (j.drop k) st := by
  conv => lhs; rw [← List.take_append_drop k j]
  rw [dot_append (by simp; lia), dot_replicate_zero, Int.zero_add]

end Numeric
