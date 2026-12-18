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

theorem getElem_zipWith3SameShape (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (hs : a.shape = r ∧ b.shape = r ∧ c.shape = r) (j : List Nat)
    (hj : InBounds j (zipWith3SameShape f a b c r hs).shape) :
    (zipWith3SameShape f a b c r hs)[j] =
      f (a[j]'(by rw [hs.1]; exact hj)) (b[j]'(by rw [hs.2.1]; exact hj))
        (c[j]'(by rw [hs.2.2]; exact hj)) := by
  obtain ⟨ha, hb, hc⟩ := hs
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b),
    getElem_eq_toArray (a := c)]
  simp only [toArray, zipWith3SameShape, Storage.toArray_ofFn, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · exact getElem_congr_idx (by rw [ha])
  · exact getElem_congr_idx (by rw [hb])
  · exact getElem_congr_idx (by rw [hc])

theorem getElem_zipWith3Scalars (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (hs : a.shape = r ∧ b.shape.size = 1 ∧ c.shape.size = 1)
    (j : List Nat) (hj : InBounds j (zipWith3Scalars f a b c r hs).shape) (jb jc : List Nat)
    (hjb : InBounds jb b.shape) (hjc : InBounds jc c.shape) :
    (zipWith3Scalars f a b c r hs)[j] = f (a[j]'(by rw [hs.1]; exact hj)) b[jb] c[jc] := by
  obtain ⟨ha, hb, hc⟩ := hs
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b),
    getElem_eq_toArray (a := c)]
  simp only [toArray, zipWith3Scalars, Storage.toArray_ofFn, Array.getElem_ofFn, Storage.get_eq']
  have hb0 := Shape.flatIndex_lt hjb
  have hc0 := Shape.flatIndex_lt hjc
  congr 1
  · exact getElem_congr_idx (by rw [ha])
  · exact getElem_congr_idx (by lia)
  · exact getElem_congr_idx (by lia)

theorem getElem_zipWith3ScalarsSame (f : α → α → α → α) (a b c : NDArray α) (r : Shape)
    (hs : a.shape = r ∧ b.shape.size = 1 ∧ c.shape.size = 1) (j : List Nat)
    (hj : InBounds j (zipWith3ScalarsSame f a b c r hs).shape) (jb jc : List Nat)
    (hjb : InBounds jb b.shape) (hjc : InBounds jc c.shape) :
    (zipWith3ScalarsSame f a b c r hs)[j] = f (a[j]'(by rw [hs.1]; exact hj)) b[jb] c[jc] := by
  obtain ⟨ha, hb, hc⟩ := hs
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b),
    getElem_eq_toArray (a := c)]
  simp only [toArray, zipWith3ScalarsSame, Storage.toArray_mapSame, Array.getElem_map,
    Storage.get_eq']
  have hb0 := Shape.flatIndex_lt hjb
  have hc0 := Shape.flatIndex_lt hjc
  congr 1
  · exact getElem_congr_idx (by rw [ha])
  · exact getElem_congr_idx (by lia)
  · exact getElem_congr_idx (by lia)

end NDArray

end Numeric
