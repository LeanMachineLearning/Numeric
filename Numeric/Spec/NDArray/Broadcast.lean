/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
import all Numeric.NDArray.Broadcast
public import Numeric.Spec.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# Properties of `Numeric.NDArray.Broadcast`

The theorems about the definitions of `Numeric.NDArray.Broadcast`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Broadcast`.
-/

public section


universe u v w

namespace Numeric

theorem broadcastsTo_refl (s : Shape) : BroadcastsTo s s := by
  simp [BroadcastsTo, broadcastCompat_refl]

theorem broadcastCombine_isSome : {s t r : Shape} → BroadcastCompat s r → BroadcastCompat t r →
    (broadcastCombine s t).isSome
  | [], [], [], _, _ => rfl
  | a :: s, b :: t, c :: r, hs, ht => by
    have ih := broadcastCombine_isSome hs.2 ht.2
    simp only [broadcastCombine]
    obtain ⟨hac, -⟩ := hs
    obtain ⟨hbc, -⟩ := ht
    split
    · simpa using ih
    · split
      · simpa using ih
      · lia
  | [], [], _ :: _, _, h => by simp at h
  | [], _ :: _, [], _, h => by simp at h
  | [], _ :: _, _ :: _, h, _ => by simp at h
  | _ :: _, [], [], h, _ => by simp at h
  | _ :: _, [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], h, _ => by simp at h

theorem length_of_broadcastShapes {s t r : Shape} (h : broadcastShapes s t = some r) :
    r.length = max s.length t.length := by
  rw [← (broadcastCombine_spec h).1.length_eq, length_padLeft]; lia

/-- Two shapes broadcast together exactly when some shape is a broadcast of both. -/
theorem isSome_broadcastShapes_iff {s t : Shape} :
    (broadcastShapes s t).isSome ↔ ∃ r, BroadcastsTo s r ∧ BroadcastsTo t r := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
    exact ⟨r, broadcastsTo_of_broadcastShapes hr⟩
  · rintro ⟨r, hs, ht⟩
    rw [broadcastsTo_iff_padLeft] at hs ht
    obtain ⟨k, hk⟩ : ∃ k, r.length = k + max s.length t.length := ⟨r.length - max s.length t.length, by lia⟩
    have hpad : ∀ u : Shape, u.length ≤ max s.length t.length →
        padLeft u r.length = List.replicate k 1 ++ padLeft u (max s.length t.length) := by
      intro u hu
      rw [padLeft, padLeft, ← List.append_assoc, List.replicate_append_replicate, hk]
      congr 2
      lia
    have hsplit := List.take_append_drop k r
    have hlk : (List.replicate k 1).length = (r.take k).length := by simp; lia
    have hs' := hs.2
    have ht' := ht.2
    rw [hpad s (by lia)] at hs'
    rw [hpad t (by lia)] at ht'
    rw [← hsplit] at hs' ht'
    exact broadcastCombine_isSome (hs'.append_right hlk) (ht'.append_right hlk)

theorem broadcastShapes_of_eq {s t : Shape} (h : s = t) : broadcastShapes s t = some t := by
  rw [h, broadcastShapes_self]

theorem broadcastIndexAux_self : {s : Shape} → {j : List Nat} → InBounds j s →
    broadcastIndexAux s j = j
  | [], [], _ => rfl
  | a :: s, j :: js, hj => by
    simp only [broadcastIndexAux, broadcastIndexAux_self hj.2, List.cons.injEq, and_true]
    split
    · have := hj.1; lia
    · rfl

theorem broadcastIndex_self {s : Shape} {j : List Nat} (hj : InBounds j s) :
    broadcastIndex s j = j := by
  simp [broadcastIndex, hj.length_eq, broadcastIndexAux_self hj]

/-! ### Strides -/

open Shape

/-! ### Arrays -/

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

@[simp] theorem getElem_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastTo r h).shape) :
    (a.broadcastTo r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) :=
  getElem_gatherCert ..

@[simp] theorem getElem_broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastIfNeeded r h).shape) :
    (a.broadcastIfNeeded r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) := by
  have hj' : InBounds j r := by simpa using hj
  by_cases hr : a.shape = r
  · have e : a.broadcastIfNeeded r h = a := by unfold broadcastIfNeeded; simp [hr]
    rw [getElem_of_eq e]
    exact getElem_congr (broadcastIndex_self (hr ▸ hj')).symm _
  · have e : a.broadcastIfNeeded r h = a.broadcastTo r h := by unfold broadcastIfNeeded; simp [hr]
    rw [getElem_of_eq e, getElem_broadcastTo]

theorem shape_zipWith (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : (zipWith f a b r h).shape = r := by
  unfold zipWith
  split
  · rename_i hs
    rw [shape_zipWithSameShape]
    rw [broadcastShapes_of_eq hs] at h
    rw [hs]
    exact Option.some.inj h
  · simp

@[simp] theorem getElem_zipWith (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (zipWith f a b r h).shape) :
    (zipWith f a b r h)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_zipWith f a b r h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_zipWith f a b r h ▸ hj))) := by
  have hj' : InBounds j r := shape_zipWith f a b r h ▸ hj
  by_cases hs : a.shape = b.shape
  · have e : zipWith f a b r h = zipWithSameShape f a b hs := by
      unfold zipWith; simp only [hs, ↓reduceDIte]
    have hja : InBounds j a.shape := by
      rw [broadcastShapes_of_eq hs] at h; cases h; rwa [hs]
    have hjb : InBounds j b.shape := hs ▸ hja
    rw [getElem_of_eq e, getElem_congr (a := a) (broadcastIndex_self hja),
      getElem_congr (a := b) (broadcastIndex_self hjb)]
    exact getElem_zipWithSameShape f a b hs j hja
  · have e : zipWith f a b r h = zipWithSameShape f
        (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1)
        (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2) (by simp) := by
      unfold zipWith; simp only [hs, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithSameShape]
    have hja : InBounds j (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1).shape := by
      simpa using hj'
    have hjb : InBounds j (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2).shape := by
      simpa using hj'
    rw [← getElem_broadcastIfNeeded a r _ j hja, ← getElem_broadcastIfNeeded b r _ j hjb]
    rfl

theorem zipWith!_eq (f : α → β → γ) (a : NDArray α) (b : NDArray β) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : zipWith! f a b = zipWith f a b r h := by
  unfold zipWith!
  split
  · rename_i r' h'
    have : r' = r := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem zipWith?_eq (f : α → β → γ) (a : NDArray α) (b : NDArray β) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : zipWith? f a b = some (zipWith f a b r h) := by
  unfold zipWith?
  split
  · rename_i r' h'
    have : r' = r := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem zipWith?_eq_none (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : broadcastShapes a.shape b.shape = none) : zipWith? f a b = none := by
  unfold zipWith?
  split
  · rename_i r' h'
    rw [h] at h'
    cases h'
  · rfl

theorem shape_zipWith! (f : α → β → γ) (a : NDArray α) (b : NDArray β) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (zipWith! f a b).shape = r := by
  rw [zipWith!_eq f a b h, shape_zipWith]

theorem getElem_zipWith! (f : α → β → γ) (a : NDArray α) (b : NDArray β) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (zipWith! f a b).shape) :
    (zipWith! f a b)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_zipWith! f a b h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_zipWith! f a b h ▸ hj))) := by
  rw [getElem_of_eq (zipWith!_eq f a b h), getElem_zipWith]

/-- On arrays of the same shape, `zipWith!` combines the entries at the same multi-index. -/
theorem getElem_zipWith!_of_shape_eq (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (hs : a.shape = b.shape) (j : List Nat) (hj : InBounds j (zipWith! f a b).shape) :
    (zipWith! f a b)[j] =
      f (a[j]'(by rwa [shape_zipWith! f a b (broadcastShapes_of_eq hs), ← hs] at hj))
        (b[j]'(by rwa [shape_zipWith! f a b (broadcastShapes_of_eq hs)] at hj)) := by
  have h : broadcastShapes a.shape b.shape = some b.shape := broadcastShapes_of_eq hs
  have hjb : InBounds j b.shape := by rwa [shape_zipWith! f a b h] at hj
  rw [getElem_zipWith! f a b h]
  congr 1
  · exact getElem_congr (broadcastIndex_self (hs ▸ hjb)) _
  · exact getElem_congr (broadcastIndex_self hjb) _

theorem add_def [Add α] (a b : NDArray α) : a + b = zipWith! (· + ·) a b := by rfl
theorem sub_def [Sub α] (a b : NDArray α) : a - b = zipWith! (· - ·) a b := by rfl
theorem mul_def [Mul α] (a b : NDArray α) : a * b = zipWith! (· * ·) a b := by rfl
theorem div_def [Div α] (a b : NDArray α) : a / b = zipWith! (· / ·) a b := by rfl
theorem mod_def [Mod α] (a b : NDArray α) : a % b = zipWith! (· % ·) a b := by rfl
theorem pow_def [Pow α α] (a b : NDArray α) : a ^ b = zipWith! (· ^ ·) a b := by rfl
theorem neg_def [Neg α] (a : NDArray α) : -a = map (- ·) a := by rfl

@[simp] theorem shape_neg [Neg α] (a : NDArray α) : (-a).shape = a.shape := by rfl

@[simp] theorem getElem_neg [Neg α] (a : NDArray α) (j : List Nat) (hj : InBounds j (-a).shape) :
    (-a)[j] = -(a[j]'hj) :=
  getElem_map _ a j hj

theorem shape_add [Add α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (a + b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_add [Add α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat) (hj : InBounds j (a + b).shape) :
    (a + b)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_add h ▸ hj)) +
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_add h ▸ hj)) :=
  getElem_zipWith! _ a b h j hj

theorem getElem_add_of_shape_eq [Add α] {a b : NDArray α} (hs : a.shape = b.shape) (j : List Nat)
    (hj : InBounds j (a + b).shape) :
    (a + b)[j] =
      a[j]'(by rwa [add_def, shape_zipWith! _ a b (broadcastShapes_of_eq hs), ← hs] at hj) +
        b[j]'(by rwa [add_def, shape_zipWith! _ a b (broadcastShapes_of_eq hs)] at hj) :=
  getElem_zipWith!_of_shape_eq _ a b hs j hj

theorem shape_mul [Mul α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (a * b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_mul [Mul α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat) (hj : InBounds j (a * b).shape) :
    (a * b)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_mul h ▸ hj)) *
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_mul h ▸ hj)) :=
  getElem_zipWith! _ a b h j hj

end NDArray

end Numeric
