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
## Main theorems

* `isSome_broadcastShapes_iff`: two shapes broadcast together exactly when some shape is a broadcast
  of both.
* `getElem_broadcastIndex`: the source multi-index of a broadcast, coordinate by coordinate.
* `getElem_broadcastTo`, `isSome_broadcastTo?`, `getElem_of_broadcastTo?_eq_some`.
* `getElem_zipWith`, `isSome_zipWith?`, `zipWith?_eq`, `zipWith!_eq`: entrywise operations after
  broadcasting; `zipWithSame_eq`: the in-place version computes the same array.
* `getElem_add`, `getElem_mul`, …: the arithmetic operators.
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

/-- `broadcastIndexAux s j` has one entry per axis of `s` and coordinate of `j`. -/
theorem length_broadcastIndexAux : ∀ (s : Shape) (j : List Nat),
    (broadcastIndexAux s j).length = min s.length j.length
  | [], _ => by simp [broadcastIndexAux]
  | _ :: _, [] => by simp [broadcastIndexAux]
  | _ :: s, _ :: j => by simp [broadcastIndexAux, length_broadcastIndexAux s j]

/-- The coordinate `m` of `broadcastIndexAux s j`: `0` along an axis of length `1`, `j[m]`
otherwise. -/
theorem getElem_broadcastIndexAux : ∀ (s : Shape) (j : List Nat) (m : Nat)
    (hm : m < (broadcastIndexAux s j).length),
    (broadcastIndexAux s j)[m] = if s[m]'(by
        rw [length_broadcastIndexAux] at hm; lia) = 1 then 0 else j[m]'(by
        rw [length_broadcastIndexAux] at hm; lia)
  | [], _, m, hm => by simp [broadcastIndexAux] at hm
  | _ :: _, [], m, hm => by simp [broadcastIndexAux] at hm
  | a :: s, x :: j, 0, hm => by simp [broadcastIndexAux]
  | a :: s, x :: j, m + 1, hm => by
    simp only [broadcastIndexAux, List.getElem_cons_succ]
    exact getElem_broadcastIndexAux s j m _

/-- The coordinate `m` of the multi-index of an array of shape `s` broadcast to `j`: `0` along an
axis of length `1`, and otherwise the coordinate of `j` along the aligned axis (the axes are aligned
on the last ones). -/
theorem getElem_broadcastIndex {s : Shape} {j : List Nat} (hl : s.length ≤ j.length) (m : Nat)
    (hm : m < (broadcastIndex s j).length) :
    (broadcastIndex s j)[m] = if s[m]'(by
        simp [broadcastIndex, length_broadcastIndexAux] at hm; lia) = 1 then 0
      else j[j.length - s.length + m]'(by
        simp [broadcastIndex, length_broadcastIndexAux] at hm; lia) := by
  have e := getElem_broadcastIndexAux s (j.drop (j.length - s.length)) m (by
    simpa [broadcastIndex] using hm)
  simp only [List.getElem_drop] at e
  exact e

/-- The multi-index of the source of a broadcast has one coordinate per axis of the source. -/
theorem length_broadcastIndex {s : Shape} {j : List Nat} (hl : s.length ≤ j.length) :
    (broadcastIndex s j).length = s.length := by
  simp [broadcastIndex, length_broadcastIndexAux]; lia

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

/-- `broadcastTo?` on a shape to which `a` broadcasts is `broadcastTo`. -/
theorem broadcastTo?_eq {a : NDArray α} {r : Shape} (h : BroadcastsTo a.shape r) :
    a.broadcastTo? r = some (a.broadcastTo r h) := by
  simp [broadcastTo?, h]

/-- `broadcastTo?` succeeds exactly when the shape of `a` broadcasts to `r`. -/
theorem isSome_broadcastTo? (a : NDArray α) (r : Shape) :
    (a.broadcastTo? r).isSome ↔ BroadcastsTo a.shape r := by
  unfold broadcastTo?
  split <;> simp_all

/-- A successful `broadcastTo? r` has the shape `r`. -/
theorem shape_of_broadcastTo?_eq_some {a b : NDArray α} {r : Shape} (h : a.broadcastTo? r = some b) :
    b.shape = r := by
  unfold broadcastTo? at h
  split at h
  · cases h; exact shape_broadcastTo ..
  · cases h

/-- The entry at `j` of a successful `broadcastTo?` is the entry of `a` at `broadcastIndex a.shape j`:
`j` without its leading coordinates, with `0` along the axes of length `1`. -/
theorem getElem_of_broadcastTo?_eq_some {a b : NDArray α} {r : Shape} (h : a.broadcastTo? r = some b)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
      ((isSome_broadcastTo? a r).1 (by rw [h]; rfl)) (shape_of_broadcastTo?_eq_some h ▸ hj)) := by
  unfold broadcastTo? at h
  split at h
  · cases h; exact getElem_broadcastTo ..
  · cases h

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
  simp only [toArray, zipWithRows, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · exact getElem_congr_idx (bcastPos_flatIndex ha.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hb.1 hr hj')

theorem shape_zipWith (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : (zipWith f a b r h).shape = r := by
  unfold zipWith
  split
  · rename_i hs
    rw [shape_zipWithSameShape]
    rw [broadcastShapes_of_eq hs] at h
    rw [hs]
    exact Option.some.inj h
  · split
    · simp
    · rfl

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
  by_cases hr : r = []
  · have e : zipWith f a b r h = zipWithSameShape f
        (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1)
        (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2) (by simp) := by
      unfold zipWith; simp only [hs, hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithSameShape]
    have hja : InBounds j (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1).shape := by
      simpa using hj'
    have hjb : InBounds j (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2).shape := by
      simpa using hj'
    rw [← getElem_broadcastIfNeeded a r _ j hja, ← getElem_broadcastIfNeeded b r _ j hjb]
    rfl
  · have e : zipWith f a b r h = zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1
        (broadcastsTo_of_broadcastShapes h).2 hr := by
      unfold zipWith; simp only [hs, hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithRows]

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

/-- `zipWith?` succeeds exactly when the shapes broadcast together. -/
theorem isSome_zipWith? (f : α → β → γ) (a : NDArray α) (b : NDArray β) :
    (zipWith? f a b).isSome ↔ (broadcastShapes a.shape b.shape).isSome := by
  cases h : broadcastShapes a.shape b.shape with
  | none => simp [zipWith?_eq_none f a b h]
  | some r => simp [zipWith?_eq f a b h]

/-- `zipWith!` is `zipWith?` where it succeeds. -/
theorem zipWith!_eq_of_zipWith?_eq_some {f : α → β → γ} {a : NDArray α} {b : NDArray β}
    {c : NDArray γ} (h : zipWith? f a b = some c) : zipWith! f a b = c := by
  cases hr : broadcastShapes a.shape b.shape with
  | none => rw [zipWith?_eq_none f a b hr] at h; cases h
  | some r =>
    rw [zipWith?_eq f a b hr, Option.some.injEq] at h
    rw [zipWith!_eq f a b hr, h]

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
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    rw [h0.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero] at hpos
    congr 1
    · exact getElem_congr_idx (by rw [har])
    · exact getElem_congr_idx hpos
  · simp only [toArray, zipWithIntoLeft, h0, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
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
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    rw [h0.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero] at hpos
    congr 1
    · exact getElem_congr_idx hpos
    · exact getElem_congr_idx (by rw [hbr])
  · simp only [toArray, zipWithIntoRight, h0, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    congr 1
    · exact getElem_congr_idx hpos
    · exact getElem_congr_idx (by rw [hbr])

theorem zipWithSame_eq (f : α → α → α) (a b : NDArray α) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : zipWithSame f a b r h = zipWith f a b r h := by
  unfold zipWithSame
  split
  · rename_i hs
    rw [zipWithSameShapeSame_eq]
    unfold zipWith
    simp only [hs, ↓reduceDIte]
  · rename_i hs
    split
    · rfl
    · rename_i hr
      have hz : zipWith f a b r h = zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1
          (broadcastsTo_of_broadcastShapes h).2 hr := by
        unfold zipWith
        simp only [hs, hr, ↓reduceDIte]
      rw [hz]
      split
      · rename_i har
        apply ext (by simp)
        intro j h₁ h₂
        rw [getElem_zipWithIntoLeft, getElem_zipWithRows]
        congr 1
        have hj : InBounds j a.shape := by rw [har]; simpa using h₁
        exact getElem_congr (broadcastIndex_self hj).symm _
      · split
        · rename_i hbr
          apply ext (by simp)
          intro j h₁ h₂
          rw [getElem_zipWithIntoRight, getElem_zipWithRows]
          congr 1
          have hj : InBounds j b.shape := by rw [hbr]; simpa using h₁
          exact getElem_congr (broadcastIndex_self hj).symm _
        · rfl

theorem zipWithSame!_eq (f : α → α → α) (a b : NDArray α) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : zipWithSame! f a b = zipWithSame f a b r h := by
  unfold zipWithSame!
  split
  · rename_i r' h'
    have : r' = r := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem zipWithSame!_eq_zipWith! (f : α → α → α) (a b : NDArray α) :
    zipWithSame! f a b = zipWith! f a b := by
  cases hbs : broadcastShapes a.shape b.shape with
  | some r => rw [zipWithSame!_eq f a b hbs, zipWith!_eq f a b hbs, zipWithSame_eq]
  | none =>
    unfold zipWithSame! zipWith!
    split
    · rename_i h'; rw [hbs] at h'; cases h'
    · simp only [panicWithPosWithDecl, panic, panicCore]

theorem zipWithSame?_eq_zipWith? (f : α → α → α) (a b : NDArray α) :
    zipWithSame? f a b = zipWith? f a b := by
  cases hbs : broadcastShapes a.shape b.shape with
  | some r =>
    rw [zipWith?_eq f a b hbs, ← zipWithSame_eq f a b r hbs]
    unfold zipWithSame?
    split
    · rename_i r' h'
      have : r' = r := by rw [hbs] at h'; exact (Option.some.inj h').symm
      subst this
      rfl
    · rename_i h'; rw [hbs] at h'; cases h'
  | none =>
    rw [zipWith?_eq_none f a b hbs]
    unfold zipWithSame?
    split
    · rename_i h'; rw [hbs] at h'; cases h'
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

theorem shape_zipWithSame! (f : α → α → α) (a b : NDArray α) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (zipWithSame! f a b).shape = r := by
  rw [zipWithSame!_eq_zipWith!]
  exact shape_zipWith! f a b h

theorem getElem_zipWithSame! (f : α → α → α) (a b : NDArray α) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (zipWithSame! f a b).shape) :
    (zipWithSame! f a b)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_zipWithSame! f a b h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_zipWithSame! f a b h ▸ hj))) := by
  rw [getElem_of_eq (zipWithSame!_eq_zipWith! f a b), getElem_zipWith! f a b h]

theorem getElem_zipWithSame!_of_shape_eq (f : α → α → α) (a b : NDArray α) (hs : a.shape = b.shape)
    (j : List Nat) (hj : InBounds j (zipWithSame! f a b).shape) :
    (zipWithSame! f a b)[j] =
      f (a[j]'(by rwa [shape_zipWithSame! f a b (broadcastShapes_of_eq hs), ← hs] at hj))
        (b[j]'(by rwa [shape_zipWithSame! f a b (broadcastShapes_of_eq hs)] at hj)) := by
  rw [getElem_of_eq (zipWithSame!_eq_zipWith! f a b), getElem_zipWith!_of_shape_eq f a b hs]

theorem add_def [Add α] (a b : NDArray α) : a + b = zipWith! (· + ·) a b :=
  zipWithSame!_eq_zipWith! _ a b
theorem sub_def [Sub α] (a b : NDArray α) : a - b = zipWith! (· - ·) a b :=
  zipWithSame!_eq_zipWith! _ a b
theorem mul_def [Mul α] (a b : NDArray α) : a * b = zipWith! (· * ·) a b :=
  zipWithSame!_eq_zipWith! _ a b
theorem div_def [Div α] (a b : NDArray α) : a / b = zipWith! (· / ·) a b :=
  zipWithSame!_eq_zipWith! _ a b
theorem mod_def [Mod α] (a b : NDArray α) : a % b = zipWith! (· % ·) a b :=
  zipWithSame!_eq_zipWith! _ a b
theorem pow_def [Pow α α] (a b : NDArray α) : a ^ b = zipWith! (· ^ ·) a b :=
  zipWithSame!_eq_zipWith! _ a b
theorem neg_def [Neg α] (a : NDArray α) : -a = map (- ·) a := mapSame_eq_map _ a

@[simp] theorem shape_neg [Neg α] (a : NDArray α) : (-a).shape = a.shape := by rfl

@[simp] theorem getElem_neg [Neg α] (a : NDArray α) (j : List Nat) (hj : InBounds j (-a).shape) :
    (-a)[j] = -(a[j]'hj) :=
  getElem_mapSame _ a j hj

theorem shape_add [Add α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (a + b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_add [Add α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat) (hj : InBounds j (a + b).shape) :
    (a + b)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_add h ▸ hj)) +
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_add h ▸ hj)) :=
  getElem_zipWithSame! _ a b h j hj

theorem getElem_add_of_shape_eq [Add α] {a b : NDArray α} (hs : a.shape = b.shape) (j : List Nat)
    (hj : InBounds j (a + b).shape) :
    (a + b)[j] =
      a[j]'(by rwa [add_def, shape_zipWith! _ a b (broadcastShapes_of_eq hs), ← hs] at hj) +
        b[j]'(by rwa [add_def, shape_zipWith! _ a b (broadcastShapes_of_eq hs)] at hj) :=
  getElem_zipWithSame!_of_shape_eq _ a b hs j hj

theorem shape_mul [Mul α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (a * b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_mul [Mul α] {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat) (hj : InBounds j (a * b).shape) :
    (a * b)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_mul h ▸ hj)) *
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_mul h ▸ hj)) :=
  getElem_zipWithSame! _ a b h j hj

end NDArray

end Numeric
