/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Affine.Impl
public import Numeric.Properties.NDArray.Basic

/-!
# Properties of `Numeric.NDArray.Affine`

The theorems about the definitions of `Numeric.NDArray.Affine` and of its code,
`Numeric.NDArray.Affine.Impl`: the entries of the buffer kernel `Storage.concatRows`, and
`foldAffine_eq` (`foldAffine` folds over the affine gather). The definitions, and the lemmas their
code needs, are in `Numeric.NDArray.Affine`, `Numeric.NDArray.Affine.Defs` and
`Numeric.NDArray.Affine.Impl`.
-/

public section


namespace Numeric

open Shape

namespace Storage

universe w

variable {α : Type w} [Storage α]

/-- Entry `r` of row `p` of `concatRows P srcs`: entry `r` of the rows `p` of the sources, placed
side by side. -/
@[expose] def rowEntry {P : Nat} (p : Nat) (hp : p < P) :
    (srcs : List (RowSrc α P)) → (r : Nat) → r < (srcs.map (·.len)).sum → α
  | [], r, hr => absurd hr (by simp)
  | x :: xs, r, hr =>
    if h : r < x.len then (toArray x.buf)[p * x.len + r]'(by
      rw [← size_eq]; have := x.bound hp; lia)
    else rowEntry p hp xs (r - x.len) (by simp at hr; lia)

theorem toArray_appendRows {P : Nat} (p : Nat) (hp : p < P) : ∀ (acc : Buf α) (srcs : List (RowSrc α P)),
    toArray (appendRows p hp acc srcs) = toArray acc ++
      Array.ofFn (fun r : Fin (srcs.map (·.len)).sum => rowEntry p hp srcs r.val r.isLt)
  | acc, [] => by simp [appendRows]
  | acc, x :: xs => by
    rw [appendRows, toArray_appendRows, toArray_appendSlice, Array.append_assoc]
    congr 1
    apply Array.ext (by simp)
    intro r h₁ h₂
    simp only [Array.size_append, Array.size_ofFn] at h₁
    rw [Array.getElem_ofFn]
    simp only [rowEntry]
    by_cases hr : r < x.len
    · rw [Array.getElem_append_left (by simpa using hr), Array.getElem_ofFn]
      simp only [hr, ↓reduceDIte]
    · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      simp only [hr, ↓reduceDIte, Array.size_ofFn]

theorem toArray_concatRowsPush (P : Nat) (srcs : List (RowSrc α P)) :
    toArray (concatRowsPush P srcs) = Array.ofFn (fun k : Fin (P * (srcs.map (·.len)).sum) =>
      rowEntry (k / (srcs.map (·.len)).sum) (Nat.div_lt_of_lt_mul' k.isLt) srcs
        (k % (srcs.map (·.len)).sum) (Nat.mod_lt_of_lt_mul k.isLt)) := by
  simp only [concatRowsPush, ufold_eq_fold, appendRowsArr_toArray]
  rw [toArray_fold_chunks P _ (fun p hp r hr => rowEntry p hp srcs r hr)]
  · simp
  · intro p hp acc
    exact toArray_appendRows p hp acc srcs

theorem toArray_concatRows (P : Nat) (srcs : List (RowSrc α P)) :
    toArray (concatRows P srcs) = Array.ofFn (fun k : Fin (P * (srcs.map (·.len)).sum) =>
      rowEntry (k / (srcs.map (·.len)).sum) (Nat.div_lt_of_lt_mul' k.isLt) srcs
        (k % (srcs.map (·.len)).sum) (Nat.mod_lt_of_lt_mul k.isLt)) := by
  unfold concatRows
  split
  · split
    · rename_i x xs h
      obtain ⟨rfl, hx⟩ := h
      rw [toArray_appendRows]
      apply Array.ext (by simp [size_eq] at hx ⊢; lia)
      intro k h₁ h₂
      have hk : k < ((x :: xs).map (·.len)).sum := by simpa using h₂
      have e1 : k / ((x :: xs).map (·.len)).sum = 0 := Nat.div_eq_of_lt hk
      have e2 : k % ((x :: xs).map (·.len)).sum = k := Nat.mod_eq_of_lt hk
      simp only [Array.getElem_ofFn]
      rw [Nat.congr_arg₂_of_lt (fun p hp r hr => rowEntry p hp (x :: xs) r hr) _ (Nat.zero_lt_one) _ hk e1 e2]
      simp only [rowEntry]
      split
      · rename_i hkx
        rw [Array.getElem_append_left (by rw [← size_eq]; lia)]
        simp
      · rename_i hkx
        rw [Array.getElem_append_right (by rw [← size_eq]; lia), Array.getElem_ofFn]
        congr 1
        rw [size_eq] at hx
        lia
    · exact toArray_concatRowsPush ..
  · exact toArray_concatRowsPush ..

/-- Entry `p * L + r` of `concatRows`, for rows of `L` entries, is entry `r` of row `p`. -/
theorem getElem_toArray_concatRows (P : Nat) (srcs : List (RowSrc α P)) {p r : Nat} (hp : p < P)
    (hr : r < (srcs.map (·.len)).sum)
    (h : p * (srcs.map (·.len)).sum + r < (toArray (concatRows P srcs)).size) :
    (toArray (concatRows P srcs))[p * (srcs.map (·.len)).sum + r] = rowEntry p hp srcs r hr := by
  simp only [toArray_concatRows, Array.getElem_ofFn]
  exact Nat.congr_arg₂_of_lt (fun p hp r hr => rowEntry p hp srcs r hr) _ _ _ _ (Nat.mul_add_div_of_lt hr)
    (Nat.mul_add_mod_of_lt hr)

end Storage

namespace NDArray

universe u v

variable {α : Type u} [Storage α]

theorem foldAffine_eq {β : Type v} (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (op : β → α → β) (init : β) :
    a.foldAffine t o st hst h op init = (a.gatherAffine t o st hst h).foldl op init := by
  unfold foldAffine
  split
  · rw [gatherAffine_eq_gatherAffineImpl]
  · rename_i ht
    rw [foldl_eq, gatherAffine_eq_gatherAffineImpl]
    unfold gatherAffineImpl
    simp only [ht, ↓reduceDIte]
    rw [toArray_gatherAffineRowsImpl]
    unfold foldAffineRows
    simp only [ufold_eq_fold]
    rw [Storage.fold_rows_eq_foldl_ofFn op _ _ (affineRowOf a t o st h _ _ _ _ _ _ _)
      (fun r l hl => Storage.get a.buf (r.val.at l) (r.property l hl)) init]
    congr 1
    · apply Array.ext (by simp)
      intro k h₁ h₂
      simp only [Array.getElem_ofFn, Storage.get_eq']
      show (Storage.toArray a.buf)[_]'_ = (Storage.toArray a.buf)[_]'_
      congr 1
      simp only [affineRowOf]
      have hk : k < Shape.size t.dropLast * t.getLast ht := by simpa using h₁
      have hrow := (st_split hst ht ▸ h).row (eq_dropLast_append_getLast ht) rfl (by simp [hst])
        (Nat.div_lt_of_lt_mul' hk) (Nat.mod_lt_of_lt_mul hk)
      have h0 := (st_split hst ht ▸ h).row (eq_dropLast_append_getLast ht) rfl (by simp [hst])
        (Nat.div_lt_of_lt_mul' hk) (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.mod_lt_of_lt_mul hk))
      have h0' : 0 ≤ o + dot (unflattenIndex t.dropLast (k / t.getLast ht)) st.dropLast := by
        have := h0.1; lia
      rw [RowPos.at_ofInt, rowPosNat_eq h0' hrow.1]
    · simp

end NDArray

end Numeric
