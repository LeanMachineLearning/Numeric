/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.NDArray.Index.Impl
import all Numeric.NDArray.Index.Impl
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Index.Impl`

What the code of basic indexing computes, which the `@[csimp]` theorems of `Numeric.NDArray.Index`
use: `Storage.scatterRows` writes its values in the order of the rows (`Storage.toArray_scatterRows`),
and `setIndexImpl` and `fillIndexImpl` write the values at the selected positions, in the row-major
order of the selection (`toArray_setIndexImpl`, `toArray_fillIndexImpl`).
-/

public section

universe u v

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

/-- `scatterRows` writes `val` at the positions `pos` in the order of the rows, then of the entries
of each row. -/
theorem toArray_scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) :
    toArray (scatterRows Q L row pos val b hpos) =
      Nat.fold (Q * L) (fun k hk acc =>
        acc.setIfInBounds (pos (row (k / L) (Nat.div_lt_of_lt_mul' hk)) (k % L) (Nat.mod_lt_of_lt_mul hk))
          (val (row (k / L) (Nat.div_lt_of_lt_mul' hk)) (k % L) (Nat.mod_lt_of_lt_mul hk))) (toArray b) := by
  unfold scatterRows scatterRowsAux
  simp only [ufold_eq_fold]
  rw [Nat.fold_fold_eq_fold_mul Q L (fun q hq l hl (c : {c : Buf α // size c = size b}) =>
    ⟨set c.1 (pos (row q hq) l hl) (val (row q hq) l hl) (by rw [c.2]; exact hpos q hq l hl),
      by rw [size_set, c.2]⟩)]
  refine Nat.apply_fold_eq_fold (fun c : {c : Buf α // size c = size b} => toArray c.1) _ _ _ ?_ _
  intro k hk c
  simp only [toArray_set, Array.setIfInBounds_def]
  split
  · rfl
  · rename_i hn
    exact absurd (by rw [← size_eq, c.2]; exact hpos _ _ _ _) hn

end Storage

open Shape in
/-- The multi-index of `t ≠ []` at the row-major position `k` splits into the multi-index of its row
in `t.dropLast` and its position along the last axis. -/
theorem unflattenIndex_eq_dropLast_append {t : Shape} (ht : t ≠ []) {k : Nat} (hk : k < Shape.size t) :
    unflattenIndex t k = unflattenIndex t.dropLast (k / t.getLast ht) ++ [k % t.getLast ht] := by
  have hj := inBounds_unflattenIndex hk
  obtain ⟨hq, hl⟩ := NDArray.flatIndex_div_mod_getLast ht hj
  obtain ⟨hj1, -, hj3⟩ := inBounds_dropLast_append ht hj
  rw [flatIndex_unflattenIndex hk] at hq hl
  rw [hq, hl, unflattenIndex_flatIndex hj1]
  exact hj3

namespace NDArray

variable {α : Type u} [Storage α]

section Scatter

open Shape

@[simp] theorem shape_setIndexImpl (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndexImpl ops h v hv).shape = a.shape := by
  unfold setIndexImpl
  split <;> rfl

/-- The position, in `a`, of entry `l` of row `q` of the selection of a resolved index. -/
theorem affineRowOf_at_index {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops ≠ []) {k : Nat} (hk : k < Shape.size (AxisSel.outShape ops)) (ht' hst hlen hq) :
    (affineRowOf a (AxisSel.outShape ops) (AxisSel.affine ops (cstrides a.shape)).1
      (AxisSel.affine ops (cstrides a.shape)).2 (index_affineValid h) (AxisSel.outShape ops).dropLast
      ((AxisSel.outShape ops).getLast ht) (AxisSel.affine ops (cstrides a.shape)).2.dropLast
      ((AxisSel.affine ops (cstrides a.shape)).2.getLast?.getD 0) ht' hst hlen
      (k / (AxisSel.outShape ops).getLast ht) hq).1.at (k % (AxisSel.outShape ops).getLast ht) =
      flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)) := by
  have hL : 0 < (AxisSel.outShape ops).getLast ht := by
    rw [size_eq_size_dropLast_mul ht] at hk
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)
  have hl := Nat.mod_lt k hL
  have hb := (index_affineValid h).row ht' hst hlen hq hl
  have h0 := (index_affineValid h).row ht' hst hlen hq hL
  simp only [affineRowOf]
  rw [RowPos.at_ofInt, rowPosNat_eq (by simp at h0; lia) hb.1]
  have e := affineRowPos_eq (t' := (AxisSel.outShape ops).dropLast)
    (o := (AxisSel.affine ops (cstrides a.shape)).1)
    (st' := (AxisSel.affine ops (cstrides a.shape)).2.dropLast)
    (sL := (AxisSel.affine ops (cstrides a.shape)).2.getLast?.getD 0)
    (q := k / (AxisSel.outShape ops).getLast ht) (l := k % (AxisSel.outShape ops).getLast ht) hlen
  unfold affineRowPos at e
  rw [e, ← hst, ← unflattenIndex_eq_dropLast_append ht hk,
    ← index_cert h _ (inBounds_unflattenIndex hk), Int.toNat_natCast]

/-- `setIndexImpl` writes the entries of `v`, broadcast to the selection, at the selected positions
of `a`, in the row-major order of the selection. -/
theorem toArray_setIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndexImpl ops h v hv).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          (v.toArray[flatIndex v.shape (broadcastIndex v.shape (unflattenIndex (AxisSel.outShape ops) k))]'(by
            rw [size_toArray]
            exact flatIndex_lt (inBounds_broadcastIndex hv (inBounds_unflattenIndex hk)))))
        a.toArray := by
  unfold setIndexImpl
  split
  · rename_i ht
    have h1 : Shape.size (AxisSel.outShape ops) = 1 := by rw [ht]; rfl
    rw [Nat.fold_congr h1]
    simp only [Nat.fold_succ, Nat.fold_zero]
    have hu : unflattenIndex (AxisSel.outShape ops) 0 = [] := by rw [ht]; rfl
    have hpos := index_cert h [] (by rw [ht]; trivial)
    simp only [dot_nil_left, Int.add_zero] at hpos
    have hp : flatIndex a.shape (AxisSel.source ops []) = (AxisSel.affine ops (cstrides a.shape)).1.toNat := by
      lia
    have hlt := index_pos_lt h ht
    simp only [toArray, setFlat, Storage.toArray_set, Storage.get_eq', hu, hp,
      Array.setIfInBounds_def, ← Storage.size_eq, a.size_buf, hlt, ↓reduceDIte]
    congr 1
    simp [broadcastIndex, broadcastIndexAux]
  · rename_i ht
    simp only [toArray, scatterIndex, Storage.toArray_scatterRows]
    rw [Nat.fold_congr (size_eq_size_dropLast_mul ht)]
    congr 1
    funext k hk acc
    have hk' : k < Shape.size (AxisSel.outShape ops) := by
      rw [size_eq_size_dropLast_mul ht]; exact hk
    rw [affineRowOf_at_index h ht hk']
    congr 1
    simp only [Storage.get_eq']
    congr 1
    rw [bcastPos_bcastRowBase hv.1 ht, ← unflattenIndex_eq_dropLast_append ht hk']

@[simp] theorem shape_fillIndexImpl (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (x : α) : (a.fillIndexImpl ops h x).shape = a.shape := by
  unfold fillIndexImpl
  split <;> rfl

/-- `fillIndexImpl` writes `x` at the selected positions of `a`. -/
theorem toArray_fillIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) :
    (a.fillIndexImpl ops h x).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k _ acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          x) a.toArray := by
  unfold fillIndexImpl
  split
  · rename_i ht
    have h1 : Shape.size (AxisSel.outShape ops) = 1 := by rw [ht]; rfl
    rw [Nat.fold_congr h1]
    simp only [Nat.fold_succ, Nat.fold_zero]
    have hu : unflattenIndex (AxisSel.outShape ops) 0 = [] := by rw [ht]; rfl
    have hpos := index_cert h [] (by rw [ht]; trivial)
    simp only [dot_nil_left, Int.add_zero] at hpos
    have hp : flatIndex a.shape (AxisSel.source ops []) = (AxisSel.affine ops (cstrides a.shape)).1.toNat := by
      lia
    have hlt := index_pos_lt h ht
    simp only [toArray, setFlat, Storage.toArray_set, hu, hp,
      Array.setIfInBounds_def, ← Storage.size_eq, a.size_buf, hlt, ↓reduceDIte]
  · rename_i ht
    simp only [toArray, scatterIndex, Storage.toArray_scatterRows]
    rw [Nat.fold_congr (size_eq_size_dropLast_mul ht)]
    congr 1
    funext k hk acc
    have hk' : k < Shape.size (AxisSel.outShape ops) := by
      rw [size_eq_size_dropLast_mul ht]; exact hk
    rw [affineRowOf_at_index h ht hk']

end Scatter

end NDArray

end Numeric
