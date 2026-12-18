/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Compare.Defs
public import Numeric.Storage.All
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast

/-!
# The code of the comparisons of arrays

The twins of the specifications of `Numeric.NDArray.Compare`, which the `@[csimp]` theorems there
substitute in compiled code. They read the buffers in place and stop at the first entry that fails
(`uall`), instead of building lists of entries:

* `allEntries2` compares two arrays of the same shape position by position, and `allTrue` reads a
  Boolean array;
* `arrayEqualImpl` is `allEntries2` of `equalEntry`;
* `arrayEquivImpl` and `allcloseImpl?` are `allEntries2` when the shapes are equal, and otherwise
  `allEntries2` of the arrays broadcast to their common shape (`allEntriesBroadcast?`).
-/

public section

namespace Numeric

namespace NDArray

variable {α β γ : Type} [Storage α] [Storage γ]

/-- Whether `f` holds for the entries of `a` and `b`, of the same shape, at every position: the
buffers are read in place, up to the first position where `f` fails. -/
@[specialize] def allEntries2 (f : α → γ → Bool) (a : NDArray α) (b : NDArray γ)
    (h : a.shape = b.shape) : Bool :=
  uall a.shape.size fun i hi =>
    f (Storage.get a.buf i (by rw [a.size_buf]; exact hi))
      (Storage.get b.buf i (by rw [b.size_buf, ← h]; exact hi))

/-- Whether every entry of a Boolean array is true: the buffer is read in place, up to the first
false entry. -/
@[inline] def allTrue (r : NDArray Bool) : Bool :=
  uall r.shape.size fun i hi => Storage.get r.buf i (by rw [r.size_buf]; exact hi)

/-- `arrayEqual`, reading the buffers in place up to the first difference. -/
@[specialize] def arrayEqualImpl [BEq α] [HasNaN α] (a b : NDArray α) (equalNan : Bool := false) :
    Bool :=
  if h : a.shape = b.shape then allEntries2 (equalEntry equalNan) a b h else false

/-- `allEntries2` of `a` and `b` broadcast to their common shape (`broadcastIfNeeded`, which
copies only an array whose shape is not the common one), or `none` if the shapes do not broadcast
together. -/
@[specialize] def allEntriesBroadcast? (f : α → γ → Bool) (a : NDArray α) (b : NDArray γ) :
    Option Bool :=
  match hr : broadcastShapes a.shape b.shape with
  | some r => some (allEntries2 f (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes hr).1)
    (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes hr).2)
    (by rw [shape_broadcastIfNeeded, shape_broadcastIfNeeded]))
  | none => none

/-- `arrayEquiv`, reading the buffers in place up to the first difference, after broadcasting the
arrays to their common shape when the shapes differ. -/
@[specialize] def arrayEquivImpl [BEq α] (a b : NDArray α) : Bool :=
  if h : a.shape = b.shape then allEntries2 (fun x y => x == y) a b h
  else (allEntriesBroadcast? (fun x y => x == y) a b).getD false

/-- `allclose?`, reading the buffers in place up to the first entries that are not close, after
broadcasting the arrays to their common shape when the shapes differ. -/
@[specialize] def allcloseImpl? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol : Float := 1e-5) (atol : Float := 1e-8)
    (equalNan : Bool := false) : Option Bool :=
  if h : a.shape = b.shape then
    some (allEntries2 (fun x y => closeEntry rtol atol equalNan (IscloseType.toClose x : β)
      (IscloseType.toClose y)) a b h)
  else
    allEntriesBroadcast? (fun x y => closeEntry rtol atol equalNan (IscloseType.toClose x : β)
      (IscloseType.toClose y)) a b

end NDArray

end Numeric
