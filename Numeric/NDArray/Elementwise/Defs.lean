/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast.Defs

/-!
# Broadcasting three shapes

`broadcastShapes3 s t u` is the shape to which three arrays of shapes `s`, `t` and `u` broadcast, if
there is one (`broadcastsTo_of_broadcastShapes3`). The specification `zipWith3` of
`Numeric.NDArray.Elementwise` and its code in `Numeric.NDArray.Elementwise.Impl` both use it.
-/

public section

namespace Numeric

theorem BroadcastCompat.trans {s t u : Shape} (h₁ : BroadcastCompat s t)
    (h₂ : BroadcastCompat t u) : BroadcastCompat s u := by
  induction s generalizing t u with
  | nil =>
    cases t with
    | nil => cases u with
      | nil => trivial
      | cons => simp at h₂
    | cons => simp at h₁
  | cons a s ih =>
    cases t with
    | nil => simp at h₁
    | cons b t =>
      cases u with
      | nil => simp at h₂
      | cons c u => exact ⟨by have := h₁.1; have := h₂.1; lia, ih h₁.2 h₂.2⟩

theorem BroadcastCompat.drop {s t : Shape} (h : BroadcastCompat s t) (k : Nat) :
    BroadcastCompat (s.drop k) (t.drop k) := by
  induction k generalizing s t with
  | zero => simpa
  | succ k ih =>
    cases s with
    | nil =>
      cases t with
      | nil => simp
      | cons => simp at h
    | cons a s =>
      cases t with
      | nil => simp at h
      | cons b t => simpa using ih h.2

theorem BroadcastsTo.trans {s t u : Shape} (h₁ : BroadcastsTo s t) (h₂ : BroadcastsTo t u) :
    BroadcastsTo s u := by
  obtain ⟨hl₁, hc₁⟩ := h₁
  obtain ⟨hl₂, hc₂⟩ := h₂
  refine ⟨by lia, ?_⟩
  have h := hc₂.drop (t.length - s.length)
  rw [List.drop_drop] at h
  have e : u.length - t.length + (t.length - s.length) = u.length - s.length := by lia
  rw [e] at h
  exact hc₁.trans h

/-- The shape to which three arrays of shapes `s`, `t` and `u` broadcast, if there is one. -/
@[expose] def broadcastShapes3 (s t u : Shape) : Option Shape :=
  (broadcastShapes s t).bind fun r => broadcastShapes r u

theorem broadcastsTo_of_broadcastShapes3 {s t u r : Shape} (h : broadcastShapes3 s t u = some r) :
    BroadcastsTo s r ∧ BroadcastsTo t r ∧ BroadcastsTo u r := by
  unfold broadcastShapes3 at h
  cases hst : broadcastShapes s t with
  | none => simp [hst] at h
  | some r' =>
    simp only [hst, Option.bind_some] at h
    have h₁ := broadcastsTo_of_broadcastShapes hst
    have h₂ := broadcastsTo_of_broadcastShapes h
    exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.1, h₂.2⟩

end Numeric
