/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast.Impl
public import Numeric.Properties.NDArray.Affine
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast.Impl

/-!
# Properties of the code of broadcasting

The entries of the twins and kernels of `Numeric.NDArray.Broadcast.Impl`: `getElem_zipWithRows`,
`getElem_zipWithIntoLeft`, `getElem_zipWithIntoRight`, `getElem_broadcastToImpl`,
`getElem_broadcastIfNeededImpl` and `getElem_zipWithImpl`. They give the entries of the
specifications of `Numeric.NDArray.Broadcast`, whose `@[csimp]` theorems use them.
-/

public section

universe u v w

namespace Numeric

namespace NDArray

open Shape

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

@[simp] theorem shape_zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) :
    (zipWithRows f a b r ha hb hr).shape = r := by
  rfl

/-- The row-major position in `r ≠ []` of `j` splits into the position of its row and its last
entry. -/
theorem flatIndex_div_mod_getLast {r : Shape} (hr : r ≠ []) {j : List Nat} (hj : InBounds j r) :
    flatIndex r j / r.getLast hr = flatIndex r.dropLast j.dropLast ∧
      flatIndex r j % r.getLast hr = j.getLast?.getD 0 := by
  obtain ⟨hj1, hj2, hj3⟩ := inBounds_dropLast_append hr hj
  have hlen : j.dropLast.length = r.dropLast.length := hj1.length_eq
  have hflat : flatIndex r j =
      flatIndex r.dropLast j.dropLast * r.getLast hr + j.getLast?.getD 0 := by
    conv => lhs; rw [eq_dropLast_append_getLast hr, hj3]
    exact flatIndex_append_singleton hlen
  have hpos : 0 < r.getLast hr := by lia
  constructor
  · rw [hflat, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj2, Nat.zero_add]
  · rw [hflat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2]

/-- The source entry in an array of shape `s` broadcast to `r ≠ []` of the entry at `j`. -/
theorem bcastPos_flatIndex {s r : Shape} (h : s.length ≤ r.length) (hr : r ≠ []) {j : List Nat}
    (hj : InBounds j r) :
    bcastPos (bcastRowBase s r (flatIndex r j / r.getLast hr)) (bcastStep s r)
        (flatIndex r j % r.getLast hr) = flatIndex s (broadcastIndex s j) := by
  obtain ⟨hq, hl⟩ := flatIndex_div_mod_getLast hr hj
  obtain ⟨hj1, -, hj3⟩ := inBounds_dropLast_append hr hj
  rw [hq, hl, bcastPos_bcastRowBase h hr, unflattenIndex_flatIndex hj1, ← hj3]

theorem getElem_zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWithRows f a b r ha hb hr).shape) :
    (zipWithRows f a b r ha hb hr)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex ha (by simpa using hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex hb (by simpa using hj))) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b)]
  simp only [toArray, zipWithRows]
  simp only [Storage.toArray_zipOdo _ _
    (fun pa pb (hok : RowOk a b (r.getLast hr) (bcastStep a.shape r) (bcastStep b.shape r) pa pb) l hl =>
      f (Storage.get a.buf (bcastPos pa.toNat (bcastStep a.shape r) l) (hok l hl).1)
        (Storage.get b.buf (bcastPos pb.toNat (bcastStep b.shape r) l) (hok l hl).2))
    (toArray_zipRow f a b _ _ _), Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn,
    Storage.get_eq', Int.zero_add]
  have e : ∀ (st : List Int) (q : Nat), (dot (unflattenIndex r.dropLast q) st).toNat =
      rowBase r.dropLast st q := fun _ _ => rfl
  simp only [e]
  congr 1
  · exact getElem_congr_idx (bcastPos_flatIndex ha.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hb.1 hr hj')

@[simp] theorem shape_zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) :
    (zipWithIntoLeft f a b r har hb hr).shape = r := by
  unfold zipWithIntoLeft
  dsimp only
  split <;> rfl

theorem getElem_zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWithIntoLeft f a b r har hb hr).shape) :
    (zipWithIntoLeft f a b r har hb hr)[j] =
      f (a[j]'(by rw [har]; simpa using hj))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex hb (by simpa using hj))) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b)]
  have hpos := bcastPos_flatIndex hb.1 hr hj'
  by_cases h0 : bcastStep b.shape r = 0 ∧ 0 < r.getLast hr
  · simp only [toArray, zipWithIntoLeft, h0, and_self, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq',
      getElem_rowBases (length_bcastRowStrides hb.1)]
    rw [h0.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero] at hpos
    congr 1
    · exact getElem_congr_idx (by rw [har])
    · exact getElem_congr_idx hpos
  · simp only [toArray, zipWithIntoLeft, h0, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq',
      getElem_rowBases (length_bcastRowStrides hb.1)]
    congr 1
    · exact getElem_congr_idx (by rw [har])
    · exact getElem_congr_idx hpos

@[simp] theorem shape_zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) :
    (zipWithIntoRight f a b r ha hbr hr).shape = r := by
  unfold zipWithIntoRight
  dsimp only
  split <;> rfl

theorem getElem_zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWithIntoRight f a b r ha hbr hr).shape) :
    (zipWithIntoRight f a b r ha hbr hr)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex ha (by simpa using hj)))
        (b[j]'(by rw [hbr]; simpa using hj)) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b)]
  have hpos := bcastPos_flatIndex ha.1 hr hj'
  by_cases h0 : bcastStep a.shape r = 0 ∧ 0 < r.getLast hr
  · simp only [toArray, zipWithIntoRight, h0, and_self, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq',
      getElem_rowBases (length_bcastRowStrides ha.1)]
    rw [h0.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero] at hpos
    congr 1
    · exact getElem_congr_idx hpos
    · exact getElem_congr_idx (by rw [hbr])
  · simp only [toArray, zipWithIntoRight, h0, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq',
      getElem_rowBases (length_bcastRowStrides ha.1)]
    congr 1
    · exact getElem_congr_idx hpos
    · exact getElem_congr_idx (by rw [hbr])

theorem getElem_broadcastToImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastToImpl r h).shape) :
    (a.broadcastToImpl r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) := by
  simp only [broadcastToImpl]
  exact getElem_gatherCert ..

theorem getElem_broadcastIfNeededImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastIfNeededImpl r h).shape) :
    (a.broadcastIfNeededImpl r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) := by
  by_cases hr : a.shape = r
  · have e : a.broadcastIfNeededImpl r h = a := by
      unfold broadcastIfNeededImpl; simp only [hr, ↓reduceIte]
    rw [getElem_of_eq e]
    exact getElem_congr (broadcastIndex_self (by simpa [hr] using hj)).symm _
  · have e : a.broadcastIfNeededImpl r h = a.broadcastToImpl r h := by
      unfold broadcastIfNeededImpl; simp only [hr, ↓reduceIte]
    rw [getElem_of_eq e, getElem_broadcastToImpl]

theorem shape_zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : (zipWithImpl f a b r h).shape = r := by
  unfold zipWithImpl
  split
  · rename_i hs
    rw [shape_zipWithSameShape]
    rw [broadcastShapes_of_eq hs] at h
    rw [hs]
    exact Option.some.inj h
  · split
    · simp
    · rfl

theorem getElem_zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (zipWithImpl f a b r h).shape) :
    (zipWithImpl f a b r h)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_zipWithImpl f a b r h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_zipWithImpl f a b r h ▸ hj))) := by
  have hj' : InBounds j r := shape_zipWithImpl f a b r h ▸ hj
  by_cases hs : a.shape = b.shape
  · have e : zipWithImpl f a b r h = zipWithSameShape f a b hs := by
      unfold zipWithImpl; simp only [hs, ↓reduceDIte]
    have hja : InBounds j a.shape := by
      rw [broadcastShapes_of_eq hs] at h; cases h; rwa [hs]
    have hjb : InBounds j b.shape := hs ▸ hja
    rw [getElem_of_eq e, getElem_congr (a := a) (broadcastIndex_self hja),
      getElem_congr (a := b) (broadcastIndex_self hjb)]
    exact getElem_zipWithSameShape f a b hs j hja
  by_cases hr : r = []
  · have e : zipWithImpl f a b r h = zipWithSameShape f
        (a.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).1)
        (b.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).2) (by simp) := by
      unfold zipWithImpl; simp only [hs, hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithSameShape]
    have hja : InBounds j (a.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).1).shape := by
      simpa using hj'
    have hjb : InBounds j (b.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).2).shape := by
      simpa using hj'
    rw [← getElem_broadcastIfNeededImpl a r _ j hja, ← getElem_broadcastIfNeededImpl b r _ j hjb]
    rfl
  · have e : zipWithImpl f a b r h = zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1
        (broadcastsTo_of_broadcastShapes h).2 hr := by
      unfold zipWithImpl; simp only [hs, hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithRows]

end NDArray

end Numeric
