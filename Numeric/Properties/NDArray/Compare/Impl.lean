/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Compare.Impl
import all Numeric.NDArray.Compare.Impl
public import Numeric.Properties.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Compare.Impl`

What the code of the comparisons of arrays computes, which the `@[csimp]` theorems of
`Numeric.NDArray.Compare` use: `allEntries2` holds when its function holds at every multi-index
(`allEntries2_eq_true_iff`) or, equivalently, at every position of the buffers
(`allEntries2_eq_true_iff_toArray`); `allTrue` is whether the list of entries has only `true`
(`allTrue_eq`); and on arrays of the same shape, `allTrue` of `zipWith` is `allEntries2`
(`allTrue_zipWith_of_shape_eq`).
-/

public section

namespace Numeric

open Shape

namespace NDArray

variable {α γ : Type} [Storage α] [Storage γ]

/-- `allEntries2` holds when its function holds at every position of the buffers. -/
theorem allEntries2_eq_true_iff_toArray (f : α → γ → Bool) (a : NDArray α) (b : NDArray γ)
    (h : a.shape = b.shape) :
    allEntries2 f a b h = true ↔ ∀ k (hk : k < a.toArray.size),
      f a.toArray[k] (b.toArray[k]'(by rw [size_toArray, ← h]; simpa using hk)) = true := by
  rw [allEntries2, uall_eq_true_iff]
  constructor
  · intro H k hk
    have := H k (by simpa using hk)
    simpa [toArray] using this
  · intro H k hk
    have := H k (by simpa using hk)
    simpa [toArray] using this

/-- `allEntries2` holds when its function holds at every multi-index. -/
theorem allEntries2_eq_true_iff (f : α → γ → Bool) (a : NDArray α) (b : NDArray γ)
    (h : a.shape = b.shape) :
    allEntries2 f a b h = true ↔ ∀ (j : List Nat) (hj : InBounds j a.shape),
      f a[j] (b[j]'(h ▸ hj)) = true := by
  rw [allEntries2_eq_true_iff_toArray]
  constructor
  · intro H j hj
    have := H (flatIndex a.shape j) (flatIndex_lt_size_toArray hj)
    rw [getElem_eq_toArray, getElem_eq_toArray]
    simpa [h] using this
  · intro H k hk
    have hk' : k < a.shape.size := by simpa using hk
    have := H _ (inBounds_unflattenIndex hk')
    rw [getElem_eq_toArray, getElem_eq_toArray] at this
    simpa [← h, flatIndex_unflattenIndex hk'] using this

/-- `allTrue` is whether the list of entries has only `true`. -/
theorem allTrue_eq (r : NDArray Bool) : allTrue r = r.toList.all id := by
  apply Bool.eq_iff_iff.2
  rw [allTrue, uall_eq_true_iff, List.all_eq_true]
  constructor
  · intro H x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    have := H k (by simpa [toList] using hk)
    simpa [toList, toArray] using this
  · intro H k hk
    have := H _ (List.getElem_mem (l := r.toList) (by simpa [toList] using hk))
    simpa [toList, toArray] using this

/-- On arrays of the same shape, `allTrue` of `zipWith` is `allEntries2`. -/
theorem allTrue_zipWith_of_shape_eq {β : Type} [Storage β] (f : α → β → Bool) (a : NDArray α)
    (b : NDArray β) (hs : a.shape = b.shape) (r : Shape)
    (hr : broadcastShapes a.shape b.shape = some r) :
    allTrue (zipWith f a b r hr) = allEntries2 f a b hs := by
  have er : r = a.shape := by
    rw [← hs, broadcastShapes_self] at hr
    exact (Option.some.inj hr).symm
  subst er
  apply Bool.eq_iff_iff.2
  rw [allEntries2_eq_true_iff, allTrue, uall_eq_true_iff]
  constructor
  · intro H j hj
    have := H (flatIndex a.shape j) (by simpa [shape_zipWith] using flatIndex_lt hj)
    have e := getElem_zipWith f a b a.shape hr j (by rw [shape_zipWith]; exact hj)
    rw [getElem_eq_toArray] at e
    simp only [toArray, shape_zipWith] at e
    rw [Storage.get_eq] at this
    rw [this] at e
    have hjb : InBounds j b.shape := hs ▸ hj
    simp only [broadcastIndex_self hj, broadcastIndex_self hjb] at e
    exact e.symm
  · intro H k hk
    have hk' : k < a.shape.size := by simpa [shape_zipWith] using hk
    have hu := inBounds_unflattenIndex hk'
    have e := getElem_zipWith f a b a.shape hr (unflattenIndex a.shape k)
      (by rw [shape_zipWith]; exact hu)
    rw [getElem_eq_toArray] at e
    simp only [toArray, shape_zipWith, flatIndex_unflattenIndex hk'] at e
    rw [Storage.get_eq, e]
    have hub : InBounds (unflattenIndex a.shape k) b.shape := hs ▸ hu
    simp only [broadcastIndex_self hu, broadcastIndex_self hub]
    exact H _ hu

/-- `allTrue` is `allEntries2` of the array with itself, reading its entries. -/
theorem allTrue_eq_allEntries2 (r : NDArray Bool) :
    allTrue r = allEntries2 (fun x (_ : Bool) => x) r r rfl := by
  rfl

/-- `allTrue` of `zipWith`: the entries of the arrays broadcast to the common shape satisfy `f`. -/
theorem allTrue_zipWith {β : Type} [Storage β] (f : α → β → Bool) (a : NDArray α) (b : NDArray β)
    (r : Shape) (hr : broadcastShapes a.shape b.shape = some r) :
    allTrue (zipWith f a b r hr) =
      allEntries2 f (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes hr).1)
        (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes hr).2)
        (by rw [shape_broadcastIfNeeded, shape_broadcastIfNeeded]) := by
  apply Bool.eq_iff_iff.2
  rw [allTrue_eq_allEntries2, allEntries2_eq_true_iff, allEntries2_eq_true_iff]
  constructor
  · intro H j hj
    have hj' : InBounds j (zipWith f a b r hr).shape := by
      rw [shape_zipWith]; simpa using hj
    have := H j hj'
    rw [getElem_zipWith] at this
    rw [getElem_broadcastIfNeeded, getElem_broadcastIfNeeded]
    exact this
  · intro H j hj
    have hj' : InBounds j (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes hr).1).shape := by
      rw [shape_broadcastIfNeeded]; rwa [shape_zipWith] at hj
    have := H j hj'
    rw [getElem_broadcastIfNeeded, getElem_broadcastIfNeeded] at this
    rw [getElem_zipWith]
    exact this

/-- `allEntriesBroadcast?` is `allTrue` of `zipWith?`. -/
theorem allEntriesBroadcast?_eq {β : Type} [Storage β] (f : α → β → Bool) (a : NDArray α)
    (b : NDArray β) : allEntriesBroadcast? f a b = (zipWith? f a b).map allTrue := by
  unfold allEntriesBroadcast?
  split
  · rename_i r hr
    rw [zipWith?_eq _ a b hr, Option.map_some, allTrue_zipWith]
  · rename_i hr
    rw [zipWith?_eq_none _ a b hr]
    rfl

end NDArray

end Numeric
