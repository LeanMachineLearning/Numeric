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

theorem `zipWith3_eq_zipWith3Impl` substitutes it): row by row with the kernel `zipWith3Rows`,
which reads the three broadcast arguments without materializing them, and through `zipWith3Gen`, an
`ofFn`, for a 0-dimensional result. Their theorems are in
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

/-- `zipWith3`, row by row (`zipWith3Rows`), or through `ofFn` for a 0-dimensional result. -/
@[specialize] def zipWith3Impl (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    NDArray δ :=
  if hr : r = [] then zipWith3Gen f a b c r h
  else zipWith3Rows f a b c r (broadcastsTo_of_broadcastShapes3 h).1
    (broadcastsTo_of_broadcastShapes3 h).2.1 (broadcastsTo_of_broadcastShapes3 h).2.2 hr

end NDArray

end Numeric
