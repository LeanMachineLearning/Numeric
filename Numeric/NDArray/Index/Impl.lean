/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Index.Defs
public import Numeric.NDArray.Manipulation
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Affine
public import Numeric.Properties.NDArray.Broadcast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

/-!
# The code of basic indexing

The twins of the specifications of `Numeric.NDArray.Index`, which the `@[csimp]` theorems there
substitute in compiled code, and the buffer kernels they use:

* `indexImpl` computes `index` without the new axes of the index, as an affine gather
  (`indexGather`, with `gatherCert`), or the array itself when the index selects every entry in place,
  then reshapes;
* `setIndexImpl` and `fillIndexImpl` compute `setIndex` and `fillIndex`: they write the selected
  entries row by row (`scatterIndex`, with `Storage.scatterRows`), or the single selected entry
  (`setFlat`), in place when the buffer of the array is not shared.
-/

public section

universe u v

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

/-- `scatterRows`, with the size of the buffer. -/
@[inline] def scatterRowsAux {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) : {c : Buf α // size c = size b} :=
  ufold Q (fun q hq (c : {c : Buf α // size c = size b}) =>
    let r := row q hq
    ufold L (fun l hl (c : {c : Buf α // size c = size b}) =>
      ⟨set c.1 (pos r l hl) (val r l hl) (by rw [c.2]; exact hpos q hq l hl),
        by rw [size_set, c.2]⟩) c)
    ⟨b, rfl⟩

/-- Writes, for each row `q < Q` and then each `l < L`, the entry `val r l` at the position
`pos r l` of `b`, where `r := row q` is computed once per row. The buffer is changed in place when it
is not shared. When two writes go to the same position, the last one stays. -/
@[inline] def scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) : Buf α :=
  (scatterRowsAux Q L row pos val b hpos).1

theorem size_scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) :
    size (scatterRows Q L row pos val b hpos) = size b :=
  (scatterRowsAux Q L row pos val b hpos).2

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- `index` of a resolved index, as an affine gather (a strided view, in NumPy's terms), computed
row by row, or `a` itself, without a copy, when `ops` selects every entry in place. -/
@[specialize] def indexGather (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    NDArray α :=
  if AxisSel.isIdentity ops a.shape then a
  else
    a.gatherCert (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
      (AxisSel.affine ops (cstrides a.shape)).1 (AxisSel.affine ops (cstrides a.shape)).2
      (AxisSel.length_affine h (length_cstrides _)) fun _ hj => by
        rw [flatIndex_eq_dot]
        exact AxisSel.dot_source h hj (length_cstrides _)

@[simp] theorem shape_indexGather (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) : (a.indexGather ops h).shape = AxisSel.outShape ops := by
  unfold indexGather
  split
  · rename_i hi
    exact (AxisSel.outShape_of_isIdentity hi).symm
  · exact shape_gatherCert ..

/-- `index`: the selection without the new axes (`indexGather` of `AxisSel.dropNew`), reshaped. The
new axes have length `1`, so the entries are the same, in the same order; without them, a trailing
new axis (`a[..., None]`) does not cut the rows into rows of one entry, and an index made of full
slices and new axes copies nothing. -/
@[specialize] def indexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    NDArray α :=
  (a.indexGather (AxisSel.dropNew ops) (AxisSel.valid_dropNew h)).reshape (AxisSel.outShape ops)
    (by rw [shape_indexGather, AxisSel.size_outShape_dropNew])

theorem index_cert {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape) :
    ∀ j, InBounds j (AxisSel.outShape ops) →
      (Shape.flatIndex a.shape (AxisSel.source ops j) : Int) =
        (AxisSel.affine ops (cstrides a.shape)).1 + dot j (AxisSel.affine ops (cstrides a.shape)).2 :=
  fun _ hj => by
    rw [flatIndex_eq_dot]
    exact AxisSel.dot_source h hj (length_cstrides _)

/-- The affine index map of the selection of a resolved index is valid. -/
theorem index_affineValid {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape) :
    AffineValid a (AxisSel.outShape ops) (AxisSel.affine ops (cstrides a.shape)).1
      (AxisSel.affine ops (cstrides a.shape)).2 :=
  affineValid_of_cert a (fun _ hj => AxisSel.inBounds_source h hj) (index_cert h)

/-- Replaces the entry at the row-major position `k`, in place when the buffer is not shared. -/
@[inline] def setFlat (a : NDArray α) (k : Nat) (x : α) (hk : k < a.shape.size) : NDArray α where
  shape := a.shape
  buf := Storage.set a.buf k x (by rw [a.size_buf]; exact hk)
  size_buf := by rw [Storage.size_set, a.size_buf]

/-- Writes into the entries of `a` selected by the resolved index `ops`, whose selection has the shape
`t ≠ []`, row by row along the last axis of `t`: entry `l` of row `q` gets `val (vrow q) l`, where
`vrow q` is computed once per row. In place when the buffer of `a` is not shared. -/
@[inline] def scatterIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops ≠ []) {γ : Type v}
    (vrow : (q : Nat) → q < Shape.size (AxisSel.outShape ops).dropLast → γ)
    (val : γ → (l : Nat) → l < (AxisSel.outShape ops).getLast ht → α) : NDArray α :=
  let aff := AxisSel.affine ops (cstrides a.shape)
  let st' := aff.2.dropLast
  let sL := aff.2.getLast?.getD 0
  let L := (AxisSel.outShape ops).getLast ht
  { shape := a.shape
    buf := Storage.scatterRows (Shape.size (AxisSel.outShape ops).dropLast) L
      (fun q hq => (affineRowOf a (AxisSel.outShape ops) aff.1 aff.2 (index_affineValid h)
        (AxisSel.outShape ops).dropLast L st' sL (eq_dropLast_append_getLast ht)
        (st_split (AxisSel.length_affine h (length_cstrides _)) ht)
        (by simp [st', aff, AxisSel.length_affine h (length_cstrides _)]) q hq, vrow q hq))
      (fun r l _ => r.1.1.at l) (fun r l hl => val r.2 l hl) a.buf
      (fun q hq l hl => (affineRowOf a (AxisSel.outShape ops) aff.1 aff.2 (index_affineValid h)
        (AxisSel.outShape ops).dropLast L st' sL (eq_dropLast_append_getLast ht)
        (st_split (AxisSel.length_affine h (length_cstrides _)) ht)
        (by simp [st', aff, AxisSel.length_affine h (length_cstrides _)]) q hq).2 l hl)
    size_buf := by rw [Storage.size_scatterRows, a.size_buf] }

/-- The row-major position, in `a`, of the only entry selected by a resolved index whose selection is
0-dimensional. -/
theorem index_pos_lt {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops = []) :
    (AxisSel.affine ops (cstrides a.shape)).1.toNat < a.shape.size := by
  have := index_affineValid h [] (by rw [ht]; trivial)
  simp only [dot_nil_left, Int.add_zero] at this
  lia

/-- `setIndex`, written in place, row by row, when the buffer of `a` is not shared. -/
@[specialize] def setIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) : NDArray α :=
  if ht : AxisSel.outShape ops = [] then
    a.setFlat (AxisSel.affine ops (cstrides a.shape)).1.toNat
      (Storage.get v.buf 0 (by
        rw [v.size_buf]
        have := hv.1
        rw [ht, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
        rw [this]; exact Nat.one_pos))
      (index_pos_lt h ht)
  else
    let sv := bcastStep v.shape (AxisSel.outShape ops)
    a.scatterIndex ops h ht
      (fun q hq => (⟨bcastRowBase v.shape (AxisSel.outShape ops) q, fun _ hl =>
        v.size_buf ▸ bcastPos_lt hv ht hq hl⟩ : RowBase v ((AxisSel.outShape ops).getLast ht) sv))
      (fun r l hl => Storage.get v.buf (bcastPos r.1 sv l) (r.2 l hl))

/-- `fillIndex`, written in place, row by row, when the buffer of `a` is not shared. -/
@[specialize] def fillIndexImpl (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) : NDArray α :=
  if ht : AxisSel.outShape ops = [] then
    a.setFlat (AxisSel.affine ops (cstrides a.shape)).1.toNat x (index_pos_lt h ht)
  else
    a.scatterIndex ops h ht (fun _ _ => ()) (fun _ _ _ => x)

end NDArray

end Numeric
