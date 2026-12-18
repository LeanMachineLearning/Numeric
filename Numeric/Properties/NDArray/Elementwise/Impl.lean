/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Elementwise.Impl
public import Numeric.Properties.NDArray.Broadcast.Impl
import all Numeric.NDArray.Elementwise.Impl

/-!
# Properties of the code of `zipWith3`

`getElem_zipWith3Rows` gives the entries of the kernel `zipWith3Rows`: those of the specification
`zipWith3` of `Numeric.NDArray.Elementwise`, whose `@[csimp]` theorem uses it.
-/

public section

universe u v w x

namespace Numeric

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]
  [Storage δ]

@[simp] theorem shape_zipWith3Rows (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r)
    (hc : BroadcastsTo c.shape r) (hr : r ≠ []) : (zipWith3Rows f a b c r ha hb hc hr).shape = r := by
  rfl

theorem getElem_zipWith3Rows (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r)
    (hc : BroadcastsTo c.shape r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWith3Rows f a b c r ha hb hc hr).shape) :
    (zipWith3Rows f a b c r ha hb hc hr)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex ha (by simpa using hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex hb (by simpa using hj)))
        (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex hc (by simpa using hj))) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b),
    getElem_eq_toArray (a := c)]
  simp only [toArray, zipWith3Rows, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · exact getElem_congr_idx (bcastPos_flatIndex ha.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hb.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hc.1 hr hj')

end NDArray

end Numeric
