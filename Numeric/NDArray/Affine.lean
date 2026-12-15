/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic

/-!
# Affine gathers

Many operations move entries around along an *affine* index map: the entry of the result at the
multi-index `j` is the entry of the input at the row-major position `o + dot j st`, for an offset `o`
and one stride per axis of the result. Transposes, broadcasts, slices and the fibers of reductions are
of this kind, as NumPy's strided views.

`gatherAffine` builds such a result row by row, with one addition per entry and no multi-index
computation, and `getElem_gatherAffine` gives its entries. An operation uses it by proving an affine
certificate: the row-major position of its source entry, `flatIndex a.shape (g j)`, is
`o + dot j st` (`flatIndex_eq_dot` computes row-major positions as such a dot product).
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

universe u v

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

/-- The position, in the row-major order of `a`, of entry `l` of row `q` of an affine gather to the
shape `t'` followed by an axis of length `L`. -/
def affineRowPos (t' : Shape) (o : Int) (st' : List Int) (sL : Int) (q l : Nat) : Int :=
  o + dot (unflattenIndex t' q) st' + l * sL

theorem affineRowPos_eq {t' : Shape} {o : Int} {st' : List Int} {sL : Int} {q l : Nat}
    (hst : st'.length = t'.length) :
    affineRowPos t' o st' sL q l = o + dot (unflattenIndex t' q ++ [l]) (st' ++ [sL]) := by
  rw [affineRowPos, dot_append (by simp [hst])]
  simp
  lia

/-- `(base + l * sL).toNat`, computed with natural numbers. -/
@[inline] def rowPosNat (base sL : Int) (l : Nat) : Nat :=
  if 0 ≤ sL then base.toNat + l * sL.toNat else base.toNat - l * (-sL).toNat

theorem rowPosNat_eq {base sL : Int} {l : Nat} (hb : 0 ≤ base) (h : 0 ≤ base + l * sL) :
    rowPosNat base sL l = (base + l * sL).toNat := by
  unfold rowPosNat
  split
  · rename_i hs
    have e : ((l * sL.toNat : Nat) : Int) = (l : Int) * sL := by
      push_cast; rw [Int.toNat_of_nonneg hs]
    generalize (l : Int) * sL = m at *
    lia
  · rename_i hs
    have e : ((l * (-sL).toNat : Nat) : Int) = -((l : Int) * sL) := by
      push_cast; rw [Int.toNat_of_nonneg (by lia), Int.mul_neg]
    generalize (l : Int) * sL = m at *
    lia

theorem affineRowPos_base_nonneg {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (hst : st.length = t.length) (h : AffineValid a t o st) (ht : t ≠ []) {q l : Nat}
    (hq : q < Shape.size t.dropLast) (hl : l < t.getLast ht) :
    0 ≤ o + dot (unflattenIndex t.dropLast q) st.dropLast ∧
      0 ≤ affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l ∧
      affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l < a.shape.size := by
  have hst' : st = st.dropLast ++ [st.getLast?.getD 0] := by
    have hs0 : st ≠ [] := by rintro rfl; simp at hst; exact ht (List.eq_nil_of_length_eq_zero hst.symm)
    rw [List.getLast?_eq_some_getLast hs0, Option.getD_some]
    exact (List.dropLast_concat_getLast hs0).symm
  have hlen : st.dropLast.length = t.dropLast.length := by simp [hst]
  have key : ∀ l' (hl' : l' < t.getLast ht),
      0 ≤ affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l' ∧
        affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l' < a.shape.size := by
    intro l' hl'
    rw [affineRowPos_eq hlen, ← hst']
    apply h
    have := inBounds_append (inBounds_unflattenIndex hq)
      (show InBounds [l'] [t.getLast ht] from ⟨hl', trivial⟩)
    rwa [← eq_dropLast_append_getLast ht] at this
  have h0 := key 0 (by lia)
  refine ⟨?_, key l hl⟩
  have := h0.1
  unfold affineRowPos at this
  simpa using this

/-- The positions in a row of an affine gather, `base + l * stride`, with natural numbers only. -/
structure RowPos where
  base : Nat
  up : Nat
  down : Nat
  nonneg : Bool

/-- The position of entry `l` of the row. -/
@[inline] def RowPos.at (r : RowPos) (l : Nat) : Nat :=
  if r.nonneg then r.base + l * r.up else r.base - l * r.down

/-- The positions `base + l * stride` of a row, for integers `base` and `stride`. -/
def RowPos.ofInt (base stride : Int) : RowPos :=
  ⟨base.toNat, stride.toNat, (-stride).toNat, decide (0 ≤ stride)⟩

theorem RowPos.at_ofInt (base stride : Int) (l : Nat) :
    (RowPos.ofInt base stride).at l = rowPosNat base stride l := by
  unfold RowPos.at RowPos.ofInt rowPosNat
  by_cases h : 0 ≤ stride <;> simp [h]

/-- The positions of row `q` of an affine gather to the shape `t`, with their bounds. -/
@[inline] def affineRow (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (ht : t ≠ []) (q : Nat)
    (hq : q < Shape.size t.dropLast) :
    {r : RowPos // ∀ l < t.getLast ht, r.at l < Storage.size a.buf} :=
  ⟨RowPos.ofInt (o + dot (unflattenIndex t.dropLast q) st.dropLast) (st.getLast?.getD 0), fun l hl => by
    have hb := affineRowPos_base_nonneg hst h ht hq hl
    rw [RowPos.at_ofInt, rowPosNat_eq hb.1 hb.2.1, a.size_buf]
    have := hb.2.2
    unfold affineRowPos at this
    lia⟩

/-- The array of shape `t` whose entry at `j` is the entry of `a` at the row-major position
`o + dot j st`. It is computed row by row, with one addition per entry. -/
@[specialize] def gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int) (hst : st.length = t.length)
    (h : AffineValid a t o st) : NDArray α :=
  if ht : t = [] then
    ofFn t fun j hj => Storage.get a.buf (o + dot j st).toNat (h.pos hj)
  else
    { shape := t
      buf := Storage.ofFn2 (Shape.size t.dropLast) (t.getLast ht)
        (affineRow a t o st hst h ht)
        (fun r l hl => Storage.get a.buf (r.val.at l) (r.property l hl))
      size_buf := by
        rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn]
        conv => rhs; rw [eq_dropLast_append_getLast ht]
        rw [size_append]
        simp }

@[simp] theorem shape_gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) :
    (a.gatherAffine t o st hst h).shape = t := by
  unfold gatherAffine
  split <;> rfl

/-- The entry of an affine gather at `j` is the entry of `a` at the row-major position
`o + dot j st`. -/
theorem getElem_gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (j : List Nat)
    (hj : InBounds j (a.gatherAffine t o st hst h).shape) :
    (a.gatherAffine t o st hst h)[j] =
      a.toArray[(o + dot j st).toNat]'(by
        rw [size_toArray]; have := h j (by simpa using hj); lia) := by
  have hj' : InBounds j t := by simpa using hj
  rw [getElem_eq_toArray]
  unfold gatherAffine
  split
  · rename_i ht
    simp only [toArray_ofFn, Array.getElem_ofFn, Storage.get_eq']
    congr 2
    subst ht
    have : j = [] := by have := hj'.length_eq; simpa using this
    subst this
    simp
  · rename_i ht
    simp only [toArray, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
    obtain ⟨hj1, hj2, hj3⟩ := inBounds_dropLast_append ht hj'
    have hlen : j.dropLast.length = t.dropLast.length := hj1.length_eq
    have hflat : flatIndex t j =
        flatIndex t.dropLast j.dropLast * t.getLast ht + j.getLast?.getD 0 := by
      conv => lhs; rw [eq_dropLast_append_getLast ht, hj3]
      exact flatIndex_append_singleton hlen
    have hpos : 0 < t.getLast ht := by lia
    have hq : flatIndex t j / t.getLast ht = flatIndex t.dropLast j.dropLast := by
      rw [hflat, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj2, Nat.zero_add]
    have hl : flatIndex t j % t.getLast ht = j.getLast?.getD 0 := by
      rw [hflat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2]
    congr 2
    have hst0 : st ≠ [] := by
      rintro rfl; simp at hst; exact ht (List.eq_nil_of_length_eq_zero hst.symm)
    have hst' : st = st.dropLast ++ [st.getLast?.getD 0] := by
      rw [List.getLast?_eq_some_getLast hst0, Option.getD_some]
      exact (List.dropLast_concat_getLast hst0).symm
    simp only [affineRow]
    rw [hq, hl, unflattenIndex_flatIndex hj1]
    have hq' : flatIndex t.dropLast j.dropLast < Shape.size t.dropLast := flatIndex_lt hj1
    have hb := affineRowPos_base_nonneg hst h ht hq' hj2
    have e := affineRowPos_eq (t' := t.dropLast) (o := o) (st' := st.dropLast)
      (sL := st.getLast?.getD 0) (q := flatIndex t.dropLast j.dropLast) (l := j.getLast?.getD 0)
      (by simp [hst])
    unfold affineRowPos at e hb
    rw [unflattenIndex_flatIndex hj1] at hb e
    rw [← hj3, ← hst'] at e
    rw [RowPos.at_ofInt, rowPosNat_eq hb.1 hb.2.1, e]

/-- Folds `op` over the entries of `a` at the positions `o + dot k st`, for the valid multi-indices
`k` of `t` in row-major order, without building the gathered array (`foldAffine_eq`). -/
@[specialize] def foldAffine {β : Type v} (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (op : β → α → β) (init : β) : β :=
  if ht : t = [] then (a.gatherAffine t o st hst h).foldl op init
  else
    Nat.fold (Shape.size t.dropLast) (fun q hq acc =>
      let r := affineRow a t o st hst h ht q hq
      Nat.fold (t.getLast ht) (fun l hl acc =>
        op acc (Storage.get a.buf (r.val.at l) (r.property l hl))) acc) init

theorem foldAffine_eq {β : Type v} (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (op : β → α → β) (init : β) :
    a.foldAffine t o st hst h op init = (a.gatherAffine t o st hst h).foldl op init := by
  unfold foldAffine
  split
  · rfl
  · rename_i ht
    rw [foldl_eq]
    unfold gatherAffine
    simp only [ht, ↓reduceDIte]
    unfold NDArray.toArray
    rw [Storage.toArray_ofFn2]
    exact Storage.fold_rows_eq_foldl_ofFn op _ _ (affineRow a t o st hst h ht)
      (fun r l hl => Storage.get a.buf (r.val.at l) (r.property l hl)) init

/-- An affine gather whose certificate holds: the entry at `j` is `a[g j]`. -/
theorem getElem_gatherAffine_of_cert (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) (j : List Nat)
    (hj : InBounds j (a.gatherAffine t o st hst h).shape) :
    (a.gatherAffine t o st hst h)[j] = a[g j]'(hg j (by simpa using hj)) := by
  have hj' : InBounds j t := by simpa using hj
  rw [getElem_gatherAffine, getElem_eq_toArray]
  congr 1
  have := hcert j hj'
  lia

theorem affineValid_of_cert (a : NDArray α) {t : Shape} {o : Int} {st : List Int}
    {g : List Nat → List Nat} (hg : ∀ j, InBounds j t → InBounds (g j) a.shape)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) :
    AffineValid a t o st := by
  intro j hj
  rw [← hcert j hj]
  have := flatIndex_lt (hg j hj)
  lia

/-- The array of shape `t` whose entry at `j` is `a[g j]`, for an index map `g` with an affine
certificate: it is an affine gather. -/
@[specialize] def gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) : NDArray α :=
  a.gatherAffine t o st hst (affineValid_of_cert a hg hcert)

@[simp] theorem shape_gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) :
    (a.gatherCert t g hg o st hst hcert).shape = t :=
  shape_gatherAffine ..

@[simp] theorem getElem_gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) (j : List Nat)
    (hj : InBounds j (a.gatherCert t g hg o st hst hcert).shape) :
    (a.gatherCert t g hg o st hst hcert)[j] = a[g j]'(hg j (by simpa using hj)) :=
  getElem_gatherAffine_of_cert a t o st hst _ g hg hcert j hj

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
