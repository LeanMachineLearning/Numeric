/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast.Defs
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# The code of broadcasting

The twins of the specifications of `Numeric.NDArray.Broadcast`, where the `@[csimp]` theorems
substitute them in compiled code: `broadcastToImpl` is an affine gather with the broadcasting
strides (`broadcastStrides`); `broadcastIfNeededImpl` returns its argument when it already has the
shape; `zipWithImpl` and `zipWithSameImpl` read the broadcast arguments row by row without
materializing them, with the kernels `zipWithRows`, `zipWithIntoLeft` and `zipWithIntoRight`.

The kernels compute the position of the first entry of each row in the buffer of an argument once
per row (`bcastRowBase`), and step along the row by `bcastStep` (`bcastPos`). Their theorems are in
`Numeric.Properties.NDArray.Broadcast.Impl`.
-/

public section

universe u v w

namespace Numeric

/-! ### Strides -/

open Shape

/-- The strides of broadcasting the shape `s` to a shape with `rlen` axes: `0` along the leading
axes and the axes of `s` of length `1`, the row-major strides of `s` elsewhere. -/
@[expose] def broadcastStrides (s : Shape) (rlen : Nat) : List Int :=
  List.replicate (rlen - s.length) 0 ++
    List.zipWith (fun n c => if n = 1 then 0 else c) s (cstrides s)

theorem length_broadcastStrides {s : Shape} {rlen : Nat} (h : s.length ≤ rlen) :
    (broadcastStrides s rlen).length = rlen := by
  simp [broadcastStrides]
  lia

theorem dot_broadcastIndexAux : ∀ (s : Shape) (j : List Nat), j.length = s.length →
    dot (broadcastIndexAux s j) (cstrides s) =
      dot j (List.zipWith (fun n c => if n = 1 then 0 else c) s (cstrides s))
  | [], [], _ => by simp [broadcastIndexAux]
  | n :: s, x :: j, h => by
    simp only [broadcastIndexAux, cstrides, List.zipWith_cons_cons, dot_cons_cons]
    rw [dot_broadcastIndexAux s j (by simpa using h)]
    split <;> simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The broadcasting certificate: the row-major position of the source entry of `j` is the dot
product of `j` with the broadcasting strides. -/
theorem flatIndex_broadcastIndex {s : Shape} {j : List Nat} (h : s.length ≤ j.length) :
    (flatIndex s (broadcastIndex s j) : Int) = 0 + dot j (broadcastStrides s j.length) := by
  rw [flatIndex_eq_dot, broadcastIndex, dot_broadcastIndexAux _ _ (by simp; lia), broadcastStrides,
    dot_eq_of_length _ (by lia), Int.zero_add]

theorem nonneg_of_mem_cstrides : ∀ {s : Shape} {x : Int}, x ∈ cstrides s → 0 ≤ x
  | [], _, h => by simp [cstrides] at h
  | _ :: s, x, h => by
    simp only [cstrides, List.mem_cons] at h
    rcases h with rfl | h
    · lia
    · exact nonneg_of_mem_cstrides h

theorem nonneg_of_mem_broadcastStrides {s : Shape} {rlen : Nat} {x : Int}
    (h : x ∈ broadcastStrides s rlen) : 0 ≤ x := by
  simp only [broadcastStrides, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | h
  · exact Int.le_refl 0
  · rw [List.mem_iff_getElem] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [List.getElem_zipWith]
    split
    · exact Int.le_refl 0
    · exact nonneg_of_mem_cstrides (List.getElem_mem _)

/-! ### Broadcasting row by row

The broadcasting kernels combine arrays broadcast to a shape `r ≠ []` without materializing the
broadcast arrays. Row `q` of the result holds the entries at `unflattenIndex r.dropLast q ++ [l]`;
the source entry of the entry `l` of the row is at position `bcastPos base step l = base + l * step`
in the buffer of an argument, where `base = bcastRowBase s r q` is computed once per row and
`step = bcastStep s r` (`0` along a broadcast axis, `1` otherwise) once per call. -/

/-- The broadcasting strides of `s` to `r`, without the last axis: the strides between rows. -/
def bcastRowStrides (s r : Shape) : List Int := (broadcastStrides s r.length).dropLast

/-- The position of the first entry of row `q` of the shape `rd ++ [n]`, for the strides `st` of the
axes of `rd`. The kernels compute `rd` and `st` once per call and this once per row. -/
def rowBase (rd : Shape) (st : List Int) (q : Nat) : Nat := (dot (unflattenIndex rd q) st).toNat

/-- The position, in the buffer of an array of shape `s` broadcast to `r`, of the first entry of row
`q` of `r`. -/
abbrev bcastRowBase (s r : Shape) (q : Nat) : Nat := rowBase r.dropLast (bcastRowStrides s r) q

/-- The distance, in the buffer of an array of shape `s` broadcast to `r`, between the source
entries of two consecutive entries along the last axis of `r`. -/
def bcastStep (s r : Shape) : Nat := ((broadcastStrides s r.length).getLast?.getD 0).toNat

/-- `base + l * step`, without a multiplication when `step` is `0` or `1`, which are the steps of
broadcasting. -/
@[inline] def bcastPos (base step l : Nat) : Nat :=
  if step = 0 then base else if step = 1 then base + l else base + l * step

theorem bcastPos_eq_add (base step l : Nat) : bcastPos base step l = base + l * step := by
  unfold bcastPos
  split
  · subst_vars; simp
  · split
    · subst_vars; simp
    · rfl

@[simp] theorem bcastPos_zero (base step : Nat) : bcastPos base step 0 = base := by
  simp [bcastPos_eq_add]

theorem bcastPos_bcastRowBase {s r : Shape} (h : s.length ≤ r.length) (hr : r ≠ []) (q l : Nat) :
    bcastPos (bcastRowBase s r q) (bcastStep s r) l =
      flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l])) := by
  have hr0 : 0 < r.length := List.length_pos_iff.2 hr
  have key : ∀ l' : Nat, (flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l'])) : Int) =
      0 + dot (unflattenIndex r.dropLast q ++ [l']) (broadcastStrides s r.length) := by
    intro l'
    have hl : (unflattenIndex r.dropLast q ++ [l']).length = r.length := by simp; lia
    rw [flatIndex_broadcastIndex (by rw [hl]; exact h), hl]
  have hnonneg : ∀ x ∈ broadcastStrides s r.length, 0 ≤ x := fun _ hx =>
    nonneg_of_mem_broadcastStrides hx
  have hlen : (broadcastStrides s r.length).length = r.length := length_broadcastStrides h
  unfold bcastRowBase rowBase bcastRowStrides bcastStep
  generalize broadcastStrides s r.length = st at key hnonneg hlen ⊢
  have hst0 : st ≠ [] := by
    intro h0; rw [h0] at hlen; exact hr (List.eq_nil_of_length_eq_zero hlen.symm)
  have hsplit : st = st.dropLast ++ [st.getLast?.getD 0] := by
    rw [List.getLast?_eq_some_getLast hst0, Option.getD_some]
    exact (List.dropLast_concat_getLast hst0).symm
  have hj' : (unflattenIndex r.dropLast q).length = st.dropLast.length := by simp [hlen]
  have key' : ∀ l' : Nat, (flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l'])) : Int) =
      dot (unflattenIndex r.dropLast q) st.dropLast + l' * st.getLast?.getD 0 := by
    intro l'
    rw [key l']
    conv => lhs; rw [hsplit]
    rw [dot_append hj']
    simp
  have h0 := key' 0
  have hsL : 0 ≤ st.getLast?.getD 0 := by
    cases hl : st.getLast? with
    | none => exact Int.le_refl 0
    | some x => exact hnonneg x (List.mem_of_getLast? hl)
  rw [bcastPos_eq_add]
  have := key' l
  simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero] at h0
  have hb : 0 ≤ dot (unflattenIndex r.dropLast q) st.dropLast := by
    rw [← h0]; exact Int.natCast_nonneg _
  have e : ((l * (st.getLast?.getD 0).toNat : Nat) : Int) = (l : Int) * st.getLast?.getD 0 := by
    push_cast; rw [Int.toNat_of_nonneg hsL]
  generalize (l : Int) * st.getLast?.getD 0 = m at *
  lia

theorem inBounds_unflattenIndex_append {r : Shape} (hr : r ≠ []) {q l : Nat}
    (hq : q < size r.dropLast) (hl : l < r.getLast hr) :
    InBounds (unflattenIndex r.dropLast q ++ [l]) r := by
  have := inBounds_append (inBounds_unflattenIndex hq) (show InBounds [l] [r.getLast hr] from ⟨hl, trivial⟩)
  rwa [← eq_dropLast_append_getLast hr] at this

theorem bcastPos_lt {s r : Shape} (h : BroadcastsTo s r) (hr : r ≠ []) {q l : Nat}
    (hq : q < size r.dropLast) (hl : l < r.getLast hr) :
    bcastPos (bcastRowBase s r q) (bcastStep s r) l < size s := by
  rw [bcastPos_bcastRowBase h.1 hr]
  exact flatIndex_lt (inBounds_broadcastIndex h (inBounds_unflattenIndex_append hr hq hl))

/-! ### Twins and kernels -/

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- `broadcastTo` as an affine gather, computed row by row. -/
@[specialize] def broadcastToImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  a.gatherCert r (broadcastIndex a.shape) (fun _ hj => inBounds_broadcastIndex h hj) 0
    (broadcastStrides a.shape r.length) (length_broadcastStrides h.1) fun j hj => by
      rw [flatIndex_broadcastIndex (by rw [hj.length_eq]; exact h.1), hj.length_eq]

@[simp] theorem shape_broadcastToImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastToImpl r h).shape = r := by
  unfold broadcastToImpl
  exact shape_gatherCert ..

/-- `broadcastIfNeeded`, returning `a` itself if it already has the shape `r`. -/
@[specialize] def broadcastIfNeededImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  if a.shape = r then a else a.broadcastToImpl r h

@[simp] theorem shape_broadcastIfNeededImpl (a : NDArray α) (r : Shape)
    (h : BroadcastsTo a.shape r) : (a.broadcastIfNeededImpl r h).shape = r := by
  unfold broadcastIfNeededImpl
  split
  · assumption
  · exact shape_broadcastToImpl a r h

/-- The positions of the first entries of a row of `zipWithRows` in the buffers of its arguments,
with the bounds of the positions of the row's entries. -/
abbrev RowPair (a : NDArray α) (b : NDArray β) (n sa sb : Nat) :=
  {p : Nat × Nat // ∀ l < n, bcastPos p.1 sa l < Storage.size a.buf ∧
    bcastPos p.2 sb l < Storage.size b.buf}

/-- Combines `a` and `b` entry by entry after broadcasting them to the shape `r ≠ []`, row by row,
without materializing the broadcast arrays. -/
@[specialize] def zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) : NDArray γ :=
  let sa := bcastStep a.shape r
  let sb := bcastStep b.shape r
  let rd := r.dropLast
  let sta := bcastRowStrides a.shape r
  let stb := bcastRowStrides b.shape r
  { shape := r
    buf := Storage.ofFn2 (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨(rowBase rd sta q, rowBase rd stb q), fun _ hl =>
        ⟨a.size_buf ▸ bcastPos_lt ha hr hq hl, b.size_buf ▸ bcastPos_lt hb hr hq hl⟩⟩ :
          RowPair a b (r.getLast hr) sa sb))
      (fun p l hl => f (Storage.get a.buf (bcastPos p.1.1 sa l) (p.2 l hl).1)
        (Storage.get b.buf (bcastPos p.1.2 sb l) (p.2 l hl).2))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn]
      conv => rhs; rw [eq_dropLast_append_getLast hr]
      rw [size_append]
      simp }

theorem size_eq_size_dropLast_mul {r : Shape} (hr : r ≠ []) :
    Shape.size r = Shape.size r.dropLast * r.getLast hr := by
  conv => lhs; rw [eq_dropLast_append_getLast hr]
  rw [size_append]
  simp

/-- The position of the first entry of a row in the buffer of `b`, with the bounds of the positions
of the row's entries. -/
abbrev RowBase (b : NDArray β) (n sb : Nat) :=
  {p : Nat // ∀ l < n, bcastPos p sb l < Storage.size b.buf}

/-- Combines `a`, of shape `r ≠ []`, with `b` broadcast to `r`, entry by entry, row by row, in place
in the buffer of `a` when it is not shared. -/
@[specialize] def zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) : NDArray α :=
  let sb := bcastStep b.shape r
  let rd := r.dropLast
  let stb := bcastRowStrides b.shape r
  if h0 : sb = 0 ∧ 0 < r.getLast hr then
    -- `b` is constant along each row: read its entry once per row.
    { shape := r
      buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
        (fun q hq => Storage.get b.buf (rowBase rd stb q) (by
          have := bcastPos_lt hb hr hq h0.2
          rw [bcastPos_zero] at this
          rw [b.size_buf]; exact this))
        (fun y _ _ x => f x y)
        a.buf (by rw [a.size_buf, har, size_eq_size_dropLast_mul hr])
      size_buf := by rw [Storage.size_mapRowsSame, a.size_buf, har] }
  else
  { shape := r
    buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨rowBase rd stb q, fun _ hl => b.size_buf ▸ bcastPos_lt hb hr hq hl⟩ :
        RowBase b (r.getLast hr) sb))
      (fun p l hl x => f x (Storage.get b.buf (bcastPos p.1 sb l) (p.2 l hl)))
      a.buf (by rw [a.size_buf, har, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf, har] }

/-- Combines `a` broadcast to `r ≠ []` with `b`, of shape `r`, entry by entry, row by row, in place
in the buffer of `b` when it is not shared. -/
@[specialize] def zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) : NDArray β :=
  let sa := bcastStep a.shape r
  let rd := r.dropLast
  let sta := bcastRowStrides a.shape r
  if h0 : sa = 0 ∧ 0 < r.getLast hr then
    -- `a` is constant along each row: read its entry once per row.
    { shape := r
      buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
        (fun q hq => Storage.get a.buf (rowBase rd sta q) (by
          have := bcastPos_lt ha hr hq h0.2
          rw [bcastPos_zero] at this
          rw [a.size_buf]; exact this))
        (fun x _ _ y => f x y)
        b.buf (by rw [b.size_buf, hbr, size_eq_size_dropLast_mul hr])
      size_buf := by rw [Storage.size_mapRowsSame, b.size_buf, hbr] }
  else
  { shape := r
    buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨rowBase rd sta q, fun _ hl => a.size_buf ▸ bcastPos_lt ha hr hq hl⟩ :
        RowBase a (r.getLast hr) sa))
      (fun p l hl y => f (Storage.get a.buf (bcastPos p.1 sa l) (p.2 l hl)) y)
      b.buf (by rw [b.size_buf, hbr, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, b.size_buf, hbr] }

/-- `zipWith`, without index computations when the shapes are equal, and row by row otherwise. -/
@[specialize] def zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray γ :=
  if hs : a.shape = b.shape then
    -- Fast path: no index computation.
    zipWithSameShape f a b hs
  else if hr : r = [] then
    zipWithSameShape f (a.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).1)
      (b.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).2)
      (by rw [shape_broadcastIfNeededImpl, shape_broadcastIfNeededImpl])
  else
    -- Read the broadcast arguments row by row.
    zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1 (broadcastsTo_of_broadcastShapes h).2 hr

/-- `zipWithSame`, writing the result in place in the buffer of an argument that has the shape of
the result, when that buffer is not shared. -/
@[specialize] def zipWithSameImpl (f : α → α → α) (a b : NDArray α) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray α :=
  if hs : a.shape = b.shape then zipWithSameShapeSame f a b hs
  else if hr : r = [] then zipWithImpl f a b r h
  else if har : a.shape = r then
    zipWithIntoLeft f a b r har (broadcastsTo_of_broadcastShapes h).2 hr
  else if hbr : b.shape = r then
    zipWithIntoRight f a b r (broadcastsTo_of_broadcastShapes h).1 hbr hr
  else zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1 (broadcastsTo_of_broadcastShapes h).2 hr

end NDArray

end Numeric
