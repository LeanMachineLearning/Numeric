/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine

/-!
# Broadcasting

NumPy's broadcasting rules, as in the array API standard: two shapes are aligned on their last axes;
aligned axes must have the same length or one of them must have length `1`; missing leading axes
count as axes of length `1`.

* `BroadcastsTo s r`: an array of shape `s` can be broadcast to the shape `r`.
* `broadcastShapes s t`: the common shape of `s` and `t`, if there is one.
* `broadcastIndex s j`: the multi-index of the entry of an array of shape `s` that broadcasting
  places at the multi-index `j` of the larger shape.
* `NDArray.broadcastTo` and `NDArray.zipWith` broadcast arrays, and the arithmetic operators on
  arrays (`+`, `-`, `*`, `/`, …) are built on `zipWith`.
-/

@[expose] public section

universe u v w

namespace Numeric

/-! ### Shapes -/

/-- `BroadcastCompat s t`: `s` and `t` have the same length, and each axis of `s` has the length of
the corresponding axis of `t` or length `1`. -/
def BroadcastCompat : Shape → Shape → Prop
  | [], [] => True
  | a :: s, b :: t => (a = b ∨ a = 1) ∧ BroadcastCompat s t
  | _, _ => False

@[simp] theorem broadcastCompat_nil_nil : BroadcastCompat [] [] ↔ True := Iff.rfl

@[simp] theorem broadcastCompat_cons_cons {a b : Nat} {s t : Shape} :
    BroadcastCompat (a :: s) (b :: t) ↔ (a = b ∨ a = 1) ∧ BroadcastCompat s t := Iff.rfl

@[simp] theorem broadcastCompat_nil_cons {b : Nat} {t : Shape} :
    BroadcastCompat [] (b :: t) ↔ False := Iff.rfl

@[simp] theorem broadcastCompat_cons_nil {a : Nat} {s : Shape} :
    BroadcastCompat (a :: s) [] ↔ False := Iff.rfl

instance instDecidableBroadcastCompat : (s t : Shape) → Decidable (BroadcastCompat s t)
  | [], [] => isTrue trivial
  | a :: s, b :: t =>
    have := instDecidableBroadcastCompat s t
    inferInstanceAs (Decidable ((a = b ∨ a = 1) ∧ BroadcastCompat s t))
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun

theorem BroadcastCompat.length_eq : {s t : Shape} → BroadcastCompat s t → s.length = t.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.length_eq]

theorem broadcastCompat_refl : (s : Shape) → BroadcastCompat s s
  | [] => trivial
  | _ :: s => ⟨Or.inl rfl, broadcastCompat_refl s⟩

theorem broadcastCompat_replicate_one : (t : Shape) →
    BroadcastCompat (List.replicate t.length 1) t
  | [] => trivial
  | _ :: t => ⟨Or.inr rfl, broadcastCompat_replicate_one t⟩

theorem broadcastCompat_append {s s' t t' : Shape} (h : BroadcastCompat s t)
    (h' : BroadcastCompat s' t') : BroadcastCompat (s ++ s') (t ++ t') := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t => exact ⟨h.1, ih h.2⟩

theorem BroadcastCompat.append_right {s s' t t' : Shape} (h : BroadcastCompat (s ++ s') (t ++ t'))
    (hl : s.length = t.length) : BroadcastCompat s' t' := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t => exact ih h.2 (by simpa using hl)

/-- `BroadcastsTo s r`: an array of shape `s` can be broadcast to the shape `r`. The shape `s` has at
most as many axes as `r`, and once both are aligned on their last axes, each axis of `s` has the
length of the corresponding axis of `r` or length `1`. -/
def BroadcastsTo (s r : Shape) : Prop :=
  s.length ≤ r.length ∧ BroadcastCompat s (r.drop (r.length - s.length))

instance (s r : Shape) : Decidable (BroadcastsTo s r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `s` padded on the left with axes of length `1`, to `n` axes. -/
def padLeft (s : Shape) (n : Nat) : Shape := List.replicate (n - s.length) 1 ++ s

@[simp] theorem length_padLeft (s : Shape) (n : Nat) : (padLeft s n).length = max n s.length := by
  simp [padLeft]
  lia

theorem broadcastsTo_iff_padLeft {s r : Shape} :
    BroadcastsTo s r ↔ s.length ≤ r.length ∧ BroadcastCompat (padLeft s r.length) r := by
  unfold BroadcastsTo padLeft
  have hkr : r.length - s.length ≤ r.length := Nat.sub_le _ _
  generalize r.length - s.length = k at *
  have hsplit := List.take_append_drop k r
  have hlen : (r.take k).length = k := by simp; lia
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    have hrep : BroadcastCompat (List.replicate k 1) (r.take k) := by
      have := broadcastCompat_replicate_one (r.take k)
      rwa [hlen] at this
    rw [← hsplit]
    exact broadcastCompat_append hrep h
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    rw [← hsplit] at h
    exact h.append_right (by simp; lia)

theorem broadcastsTo_refl (s : Shape) : BroadcastsTo s s := by
  simp [BroadcastsTo, broadcastCompat_refl]

/-- The common shape of two compatible shapes, computed axis by axis on shapes of the same length:
equal lengths stay, and a length `1` gives way to the other length. -/
def broadcastCombine : Shape → Shape → Option Shape
  | [], [] => some []
  | a :: s, b :: t =>
    if a = b ∨ b = 1 then (a :: ·) <$> broadcastCombine s t
    else if a = 1 then (b :: ·) <$> broadcastCombine s t
    else none
  | _, _ => none

theorem broadcastCombine_spec : {s t r : Shape} → broadcastCombine s t = some r →
    BroadcastCompat s r ∧ BroadcastCompat t r
  | [], [], r, h => by simp [broadcastCombine] at h; subst h; simp
  | a :: s, b :: t, r, h => by
    simp only [broadcastCombine] at h
    split at h
    · rename_i hab
      cases hst : broadcastCombine s t with
      | none => simp [hst] at h
      | some r' =>
        simp [hst] at h
        subst h
        have := broadcastCombine_spec hst
        refine ⟨⟨Or.inl rfl, this.1⟩, ⟨?_, this.2⟩⟩
        lia
    · split at h
      · rename_i hab ha
        cases hst : broadcastCombine s t with
        | none => simp [hst] at h
        | some r' =>
          simp [hst] at h
          subst h
          have := broadcastCombine_spec hst
          exact ⟨⟨Or.inr ha, this.1⟩, ⟨Or.inl rfl, this.2⟩⟩
      · simp at h
  | [], _ :: _, _, h => by simp [broadcastCombine] at h
  | _ :: _, [], _, h => by simp [broadcastCombine] at h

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

/-- The shape to which two arrays of shapes `s` and `t` broadcast, if there is one. -/
def broadcastShapes (s t : Shape) : Option Shape :=
  broadcastCombine (padLeft s (max s.length t.length)) (padLeft t (max s.length t.length))

theorem broadcastsTo_of_broadcastShapes {s t r : Shape} (h : broadcastShapes s t = some r) :
    BroadcastsTo s r ∧ BroadcastsTo t r := by
  have hc := broadcastCombine_spec h
  have hl : r.length = max s.length t.length := by
    rw [← hc.1.length_eq, length_padLeft]; lia
  rw [broadcastsTo_iff_padLeft, broadcastsTo_iff_padLeft, hl]
  exact ⟨⟨by lia, hc.1⟩, ⟨by lia, hc.2⟩⟩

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

theorem broadcastShapes_self (s : Shape) : broadcastShapes s s = some s := by
  have : ∀ s : Shape, broadcastCombine s s = some s := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => simp [broadcastCombine, ih]
  simp [broadcastShapes, padLeft, this]

theorem broadcastShapes_of_eq {s t : Shape} (h : s = t) : broadcastShapes s t = some t := by
  rw [h, broadcastShapes_self]

/-! ### Indices -/

/-- Replaces by `0` the entries of `j` along the axes of `s` of length `1`. -/
def broadcastIndexAux : Shape → List Nat → List Nat
  | a :: s, j :: js => (if a = 1 then 0 else j) :: broadcastIndexAux s js
  | _, _ => []

/-- The multi-index of the entry of an array of shape `s` that broadcasting places at the
multi-index `j` of a larger shape: drop the leading entries of `j`, and use `0` along the axes of `s`
of length `1`. -/
def broadcastIndex (s : Shape) (j : List Nat) : List Nat :=
  broadcastIndexAux s (j.drop (j.length - s.length))

theorem InBounds.drop {i : List Nat} {s : Shape} (h : InBounds i s) (k : Nat) :
    InBounds (i.drop k) (s.drop k) := by
  induction k generalizing i s with
  | zero => simpa
  | succ k ih =>
    cases i with
    | nil => cases s <;> simp_all
    | cons a i =>
      cases s with
      | nil => simp at h
      | cons n s => simpa using ih h.2

theorem inBounds_broadcastIndexAux : {s r : Shape} → {j : List Nat} → BroadcastCompat s r →
    InBounds j r → InBounds (broadcastIndexAux s j) s
  | [], [], [], _, _ => trivial
  | a :: s, b :: r, j :: js, hc, hj => by
    refine ⟨?_, inBounds_broadcastIndexAux hc.2 hj.2⟩
    split
    · lia
    · rcases hc.1 with h | h
      · exact h ▸ hj.1
      · contradiction
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem inBounds_broadcastIndex {s r : Shape} {j : List Nat} (h : BroadcastsTo s r)
    (hj : InBounds j r) : InBounds (broadcastIndex s j) s := by
  unfold broadcastIndex
  rw [hj.length_eq]
  exact inBounds_broadcastIndexAux h.2 (hj.drop _)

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

/-- The strides of broadcasting the shape `s` to a shape with `rlen` axes: `0` along the leading
axes and the axes of `s` of length `1`, the row-major strides of `s` elsewhere. -/
def broadcastStrides (s : Shape) (rlen : Nat) : List Int :=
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

/-! ### Arrays -/

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- Broadcasts `a` to the shape `r`. This is an affine gather, computed row by row. -/
@[specialize] def broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) : NDArray α :=
  a.gatherCert r (broadcastIndex a.shape) (fun _ hj => inBounds_broadcastIndex h hj) 0
    (broadcastStrides a.shape r.length) (length_broadcastStrides h.1) fun j hj => by
      rw [flatIndex_broadcastIndex (by rw [hj.length_eq]; exact h.1), hj.length_eq]

@[simp] theorem shape_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastTo r h).shape = r := by
  simp [broadcastTo]

@[simp] theorem getElem_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastTo r h).shape) :
    (a.broadcastTo r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) :=
  getElem_gatherCert ..

/-- Broadcasts `a` to the shape `r`, or returns `a` itself if it already has that shape. -/
@[specialize] def broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  if a.shape = r then a else a.broadcastTo r h

@[simp] theorem shape_broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastIfNeeded r h).shape = r := by
  unfold broadcastIfNeeded
  split
  · assumption
  · simp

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

/-- Broadcasts `a` to the shape `r`, if its shape allows it. -/
def broadcastTo? (a : NDArray α) (r : Shape) : Option (NDArray α) :=
  if h : BroadcastsTo a.shape r then some (a.broadcastTo r h) else none

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape `r`. -/
@[specialize] def zipWith (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray γ :=
  if hs : a.shape = b.shape then
    -- Fast path: no index computation.
    zipWithSameShape f a b hs
  else
    -- Broadcast both arguments (affine gathers), then combine entry by entry.
    zipWithSameShape f (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1)
      (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2)
      (by rw [shape_broadcastIfNeeded, shape_broadcastIfNeeded])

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

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape, or returns
`none` if their shapes do not broadcast together. -/
@[specialize] def zipWith? (f : α → β → γ) (a : NDArray α) (b : NDArray β) : Option (NDArray γ) :=
  match h : broadcastShapes a.shape b.shape with
  | some r => some (zipWith f a b r h)
  | none => none

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape. Panics if
their shapes do not broadcast together. -/
@[specialize] def zipWith! (f : α → β → γ) (a : NDArray α) (b : NDArray β) : NDArray γ :=
  match h : broadcastShapes a.shape b.shape with
  | some r => zipWith f a b r h
  | none => panic! s!"shapes {a.shape} and {b.shape} do not broadcast together"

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

/-! ### Arithmetic

The arithmetic operators broadcast their arguments, as in NumPy. A numeral or a scientific literal
denotes a 0-dimensional array, which broadcasts to any shape: `a + 1` adds `1` to every entry. -/

instance {n : Nat} [OfNat α n] : OfNat (NDArray α) n := ⟨scalar (OfNat.ofNat n)⟩

instance [OfScientific α] : OfScientific (NDArray α) := ⟨fun m s e => scalar (OfScientific.ofScientific m s e)⟩

instance [Add α] : Add (NDArray α) := ⟨zipWith! (· + ·)⟩
instance [Sub α] : Sub (NDArray α) := ⟨zipWith! (· - ·)⟩
instance [Mul α] : Mul (NDArray α) := ⟨zipWith! (· * ·)⟩
instance [Div α] : Div (NDArray α) := ⟨zipWith! (· / ·)⟩
instance [Mod α] : Mod (NDArray α) := ⟨zipWith! (· % ·)⟩
instance [Pow α α] : Pow (NDArray α) (NDArray α) := ⟨zipWith! (· ^ ·)⟩
instance [Neg α] : Neg (NDArray α) := ⟨map (- ·)⟩

theorem add_def [Add α] (a b : NDArray α) : a + b = zipWith! (· + ·) a b := rfl
theorem sub_def [Sub α] (a b : NDArray α) : a - b = zipWith! (· - ·) a b := rfl
theorem mul_def [Mul α] (a b : NDArray α) : a * b = zipWith! (· * ·) a b := rfl
theorem div_def [Div α] (a b : NDArray α) : a / b = zipWith! (· / ·) a b := rfl
theorem mod_def [Mod α] (a b : NDArray α) : a % b = zipWith! (· % ·) a b := rfl
theorem pow_def [Pow α α] (a b : NDArray α) : a ^ b = zipWith! (· ^ ·) a b := rfl
theorem neg_def [Neg α] (a : NDArray α) : -a = map (- ·) a := rfl

@[simp] theorem shape_neg [Neg α] (a : NDArray α) : (-a).shape = a.shape := rfl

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
