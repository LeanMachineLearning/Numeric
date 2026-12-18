/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine.Impl
import all Numeric.NDArray.Affine.Impl

/-!
# Properties of `Numeric.NDArray.Affine.Impl`

The entries of the code of the affine gathers, which the `@[csimp]` theorems of
`Numeric.NDArray.Affine` use: `getElem_gatherAffineRowsImpl` and `getElem_gatherAffineImpl` (the
entry at `j` is the entry of the input at the row-major position `o + dot j st`).
-/

public section

namespace Numeric

open Shape

namespace NDArray

universe u

variable {α : Type u} [Storage α]

theorem shape_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).shape = t := by
  rfl

theorem toArray_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).toArray =
      Array.ofFn (fun k : Fin (Shape.size t' * L) =>
        a.toArray[(o + dot (unflattenIndex t' (k / L)) st' + (k % L : Nat) * sL).toNat]'(by
          rw [size_toArray]
          have := h.row ht hst hlen (Nat.div_lt_of_lt_mul' k.isLt) (Nat.mod_lt_of_lt_mul k.isLt)
          generalize ((k % L : Nat) : Int) * sL = m at *
          lia)) := by
  unfold gatherAffineRowsImpl
  simp only [toArray]
  split
  · rename_i hs
    rw [Storage.toArray_affineOdo _ _ _ _ (toArray_contigRow a.buf L _)]
    apply Array.ext (by simp)
    intro k h₁ h₂
    simp only [Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn, hs.1]
  · split
    · rename_i hs hp
      rw [Storage.toArray_affineOdo _ _ _ _ (toArray_upRow a.buf L _)]
      apply Array.ext (by simp)
      intro k h₁ h₂
      simp only [Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn,
        Int.toNat_of_nonneg hp]
    · rename_i hs hp
      rw [Storage.toArray_affineOdo _ _ _ _ (toArray_downRow a.buf L _)]
      apply Array.ext (by simp)
      intro k h₁ h₂
      simp only [Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn,
        Int.toNat_of_nonneg (show 0 ≤ -sL by lia), Int.neg_neg]

theorem getElem_toArray_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) {j' : List Nat}
    (hj' : InBounds j' t') {l : Nat} (hl : l < L)
    (hk : flatIndex t' j' * L + l < (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).toArray.size) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).toArray[flatIndex t' j' * L + l] =
      a.toArray[(o + dot j' st' + l * sL).toNat]'(by
        rw [size_toArray]
        have := h.row ht hst hlen (flatIndex_lt hj') hl
        rw [unflattenIndex_flatIndex hj'] at this
        generalize (l : Int) * sL = m at *
        lia) := by
  have e1 : (flatIndex t' j' * L + l) / L = flatIndex t' j' := Nat.mul_add_div_of_lt hl
  have e2 : (flatIndex t' j' * L + l) % L = l := Nat.mul_add_mod_of_lt hl
  simp only [toArray_gatherAffineRowsImpl, Array.getElem_ofFn, e1, e2, unflattenIndex_flatIndex hj']

/-- The entry of `gatherAffineRowsImpl` at `j` is the entry of `a` at the row-major position
`o + dot j st`. -/
theorem getElem_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) (j : List Nat)
    (hj : InBounds j (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).shape) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen)[j] =
      a.toArray[(o + dot j st).toNat]'(h.toNat_lt (by rwa [shape_gatherAffineRowsImpl] at hj)) := by
  have hj' : InBounds j t := by rwa [shape_gatherAffineRowsImpl] at hj
  have ht0 : t ≠ [] := by rw [ht]; simp
  obtain ⟨hj1, hj2, hj3⟩ := inBounds_dropLast_append ht0 hj'
  have htd : t.dropLast = t' := by rw [ht]; simp
  have htl : t.getLast ht0 = L := by simp [ht]
  rw [htd] at hj1
  rw [htl] at hj2
  have hlen' : j.dropLast.length = t'.length := hj1.length_eq
  have hflat : flatIndex (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).shape j =
      flatIndex t' j.dropLast * L + j.getLast?.getD 0 := by
    rw [shape_gatherAffineRowsImpl]
    conv => lhs; rw [ht, hj3]
    exact flatIndex_append_singleton hlen'
  rw [getElem_eq_toArray]
  simp only [hflat]
  rw [getElem_toArray_gatherAffineRowsImpl _ _ _ _ _ _ _ _ _ _ _ _ hj1 hj2]
  congr 2
  conv => rhs; rw [hj3, hst]
  rw [dot_append (by simp [hlen, hlen'])]
  simp only [dot_cons_cons, dot_nil_left, Int.add_zero]
  lia

theorem shape_gatherAffineImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) :
    (a.gatherAffineImpl t o st hst h).shape = t := by
  unfold gatherAffineImpl
  split <;> rfl

theorem getElem_gatherAffineImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (j : List Nat)
    (hj : InBounds j (a.gatherAffineImpl t o st hst h).shape) :
    (a.gatherAffineImpl t o st hst h)[j] =
      a.toArray[(o + dot j st).toNat]'(h.toNat_lt (by rwa [shape_gatherAffineImpl] at hj)) := by
  by_cases ht : t = []
  · have e : a.gatherAffineImpl t o st hst h =
        ofFn t fun j hj => Storage.get a.buf (o + dot j st).toNat (h.pos hj) := by
      simp only [gatherAffineImpl, ht, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_ofFn, Storage.get_eq']
    rfl
  · have e : a.gatherAffineImpl t o st hst h =
        a.gatherAffineRowsImpl t o st h t.dropLast (t.getLast ht) st.dropLast (st.getLast?.getD 0)
          (eq_dropLast_append_getLast ht) (st_split hst ht) (by simp [hst]) := by
      simp only [gatherAffineImpl, ht, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_gatherAffineRowsImpl]

end NDArray

end Numeric
