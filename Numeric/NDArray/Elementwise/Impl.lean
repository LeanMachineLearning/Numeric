/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Elementwise.Defs
public import Numeric.NDArray.Broadcast.Impl

/-!
# The code of `zipWith3`

`zipWith3Impl` computes `NDArray.zipWith3` (`Numeric.NDArray.Elementwise`, where the `@[csimp]`

theorem `zipWith3_eq_zipWith3Impl` substitutes it): entry by entry when the three shapes are equal
(`zipWith3SameShape`) or when the last two arguments have one entry each, as the bounds of `clip`
often have (`zipWith3Scalars`); otherwise row by row with the kernel `zipWith3Rows`, which reads the
three broadcast arguments without materializing them, and through `zipWith3Gen`, an `ofFn`, for a
0-dimensional result. Their theorems are in
`Numeric.Properties.NDArray.Elementwise.Impl`.
-/

public section

universe u v w x

namespace Numeric

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]
  [Storage δ]

/-- The positions of the first entries of a row of `zipWith3Rows` in the buffers of its arguments,
with the bounds of the positions of the row's entries. -/
abbrev RowTriple (a : NDArray α) (b : NDArray β) (c : NDArray γ) (n sa sb sc : Nat) :=
  {p : Nat × Nat × Nat // ∀ l < n, bcastPos p.1 sa l < Storage.size a.buf ∧
    bcastPos p.2.1 sb l < Storage.size b.buf ∧ bcastPos p.2.2 sc l < Storage.size c.buf}

/-- Combines `a`, `b` and `c` entry by entry after broadcasting them to the shape `r ≠ []`, row by
row, without materializing the broadcast arrays. -/
@[specialize] def zipWith3Rows (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r)
    (hc : BroadcastsTo c.shape r) (hr : r ≠ []) : NDArray δ :=
  let sa := bcastStep a.shape r
  let sb := bcastStep b.shape r
  let sc := bcastStep c.shape r
  let rd := r.dropLast
  let sta := bcastRowStrides a.shape r
  let stb := bcastRowStrides b.shape r
  let stc := bcastRowStrides c.shape r
  { shape := r
    buf := Storage.ofFn2 (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨(rowBase rd sta q, rowBase rd stb q, rowBase rd stc q),
        fun _ hl => ⟨a.size_buf ▸ bcastPos_lt ha hr hq hl, b.size_buf ▸ bcastPos_lt hb hr hq hl,
          c.size_buf ▸ bcastPos_lt hc hr hq hl⟩⟩ : RowTriple a b c (r.getLast hr) sa sb sc))
      (fun p l hl => f (Storage.get a.buf (bcastPos p.1.1 sa l) (p.2 l hl).1)
        (Storage.get b.buf (bcastPos p.1.2.1 sb l) (p.2 l hl).2.1)
        (Storage.get c.buf (bcastPos p.1.2.2 sc l) (p.2 l hl).2.2))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_eq_size_dropLast_mul hr] }

/-- `zipWith3` through `ofFn`, used by `zipWith3Impl` for 0-dimensional results. -/
@[specialize] def zipWith3Gen (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) : NDArray δ :=
  ofFn r fun j hj =>
    f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).1 hj))
      (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.1 hj))
      (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.2 hj))

/-- `zipWith3` of three arrays of the shape `r`: entry by entry, at the same positions of the three
buffers, without index computations. -/
@[inline] def zipWith3SameShape (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (hs : a.shape = r ∧ b.shape = r ∧ c.shape = r) : NDArray δ where
  shape := r
  buf := Storage.ofFn (Storage.size a.buf) fun i =>
    f (Storage.get a.buf i i.2)
      (Storage.get b.buf i (by rw [b.size_buf, hs.2.1, ← hs.1, ← a.size_buf]; exact i.2))
      (Storage.get c.buf i (by rw [c.size_buf, hs.2.2, ← hs.1, ← a.size_buf]; exact i.2))
  size_buf := by rw [Storage.size_ofFn, a.size_buf, hs.1]

/-- `zipWith3` of an array of the shape `r` with two arrays of one entry each, such as the bounds
of `clip`: their entries are read once, then combined with each entry of `a`. -/
@[inline] def zipWith3Scalars (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (hs : a.shape = r ∧ b.shape.size = 1 ∧ c.shape.size = 1) :
    NDArray δ where
  shape := r
  buf :=
    let y := Storage.get b.buf 0 (by rw [b.size_buf, hs.2.1]; exact Nat.one_pos)
    let z := Storage.get c.buf 0 (by rw [c.size_buf, hs.2.2]; exact Nat.one_pos)
    Storage.ofFn (Storage.size a.buf) fun i => f (Storage.get a.buf i i.2) y z
  size_buf := by rw [Storage.size_ofFn, a.size_buf, hs.1]

/-- `zipWith3`: without index computations when the three shapes are equal
(`zipWith3SameShape`), or when the last two arrays have one entry each (`zipWith3Scalars`);
otherwise row by row (`zipWith3Rows`), or through `ofFn` for a 0-dimensional result. -/
@[specialize] def zipWith3Impl (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    NDArray δ :=
  if hr : r = [] then zipWith3Gen f a b c r h
  else if hs : a.shape = r ∧ b.shape = r ∧ c.shape = r then zipWith3SameShape f a b c r hs
  else if hs : a.shape = r ∧ b.shape.size = 1 ∧ c.shape.size = 1 then
    zipWith3Scalars f a b c r hs
  else zipWith3Rows f a b c r (broadcastsTo_of_broadcastShapes3 h).1
    (broadcastsTo_of_broadcastShapes3 h).2.1 (broadcastsTo_of_broadcastShapes3 h).2.2 hr

/-- `zipWith3Scalars` for a function whose result has the type of its arguments: the entries of
`b` and `c` are read once, and the result is written in place in the buffer of `a`
(`Storage.mapSame`), when that buffer is not shared. -/
@[inline] def zipWith3ScalarsSame (f : α → α → α → α) (a b c : NDArray α) (r : Shape)
    (hs : a.shape = r ∧ b.shape.size = 1 ∧ c.shape.size = 1) : NDArray α where
  shape := r
  buf :=
    let y := Storage.get b.buf 0 (by rw [b.size_buf, hs.2.1]; exact Nat.one_pos)
    let z := Storage.get c.buf 0 (by rw [c.size_buf, hs.2.2]; exact Nat.one_pos)
    Storage.mapSame (fun x => f x y z) a.buf
  size_buf := by rw [Storage.size_mapSame, a.size_buf, hs.1]

/-- `zipWith3Impl` for a function whose result has the type of its arguments: in place in the
buffer of `a` when the other two arrays have one entry each, as the bounds of `clip` often have
(`zipWith3ScalarsSame`). -/
@[specialize] def zipWith3SameImpl (f : α → α → α → α) (a b c : NDArray α) (r : Shape)
    (h : broadcastShapes3 a.shape b.shape c.shape = some r) : NDArray α :=
  if hs : a.shape = r ∧ b.shape.size = 1 ∧ c.shape.size = 1 then zipWith3ScalarsSame f a b c r hs
  else zipWith3Impl f a b c r h

end NDArray

end Numeric
