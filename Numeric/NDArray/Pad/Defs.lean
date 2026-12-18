/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Split
public import Numeric.Properties.NDArray.Index
import all Numeric.NDArray.Basic
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Index
import all Numeric.NDArray.Split

/-!
# Index maps of `pad`

The definitions that the specification `NDArray.pad?` (`Numeric.NDArray.Pad`) and its code
(`Numeric.NDArray.Pad.Impl`) share, with their lemmas: the modes (`PadMode`), the source position
along a padded axis (`padSource`), the padded shape (`padShape`), the source multi-index in the
modes other than `constant` (`padSourceIdx`), and the copy of the array in the mode `constant`
(`padShift`, `padUnshift`, `PadInterior`).
-/

@[expose] public section

universe u

namespace Numeric

/-- The modes of `pad`. -/
inductive PadMode where
  | constant | edge | reflect | symmetric | wrap
deriving @[expose] DecidableEq, Repr

/-- The position of `a`, along an axis of length `n > 0`, of the position `p` of the padded axis
counted from the first entry of `a` (`padSource_lt`). Not used for `constant`. -/
def padSource (mode : PadMode) (n : Nat) (p : Int) : Nat :=
  match mode with
  | .constant | .edge => if p < 0 then 0 else min p.toNat (n - 1)
  | .wrap => (p % n).toNat
  | .symmetric =>
    let r := (p % (2 * n : Nat)).toNat
    if r < n then r else 2 * n - 1 - r
  | .reflect =>
    if n = 1 then 0
    else
      let r := (p % (2 * n - 2 : Nat)).toNat
      if r < n then r else 2 * n - 2 - r

theorem padSource_lt (mode : PadMode) {n : Nat} (hn : 0 < n) (p : Int) : padSource mode n p < n := by
  cases mode with
  | constant | edge => simp only [padSource]; split <;> lia
  | wrap =>
    simp only [padSource]
    have h1 := Int.emod_nonneg p (b := (n : Int)) (by lia)
    have h2 := Int.emod_lt_of_pos p (b := (n : Int)) (by lia)
    lia
  | symmetric =>
    simp only [padSource]
    have h1 := Int.emod_nonneg p (b := ((2 * n : Nat) : Int)) (by lia)
    have h2 := Int.emod_lt_of_pos p (b := ((2 * n : Nat) : Int)) (by lia)
    split <;> lia
  | reflect =>
    simp only [padSource]
    split
    · exact hn
    · have h1 := Int.emod_nonneg p (b := ((2 * n - 2 : Nat) : Int)) (by lia)
      have h2 := Int.emod_lt_of_pos p (b := ((2 * n - 2 : Nat) : Int)) (by lia)
      split <;> lia

/-- The shape of `a` padded by `widths`. -/
def padShape (s : Shape) (widths : List (Nat × Nat)) : Shape :=
  (s.zip widths).map fun (n, w) => w.1 + n + w.2

open Shape

/-- The multi-index of `a` of the multi-index `i` of `a` padded by `widths` in a mode other than
`constant`. Axes of length `0` are not padded. -/
def padSourceIdx (mode : PadMode) : Shape → List (Nat × Nat) → List Nat → List Nat
  | n :: s, w :: ws, i :: is =>
    (if n = 0 then i else padSource mode n ((i : Int) - w.1)) :: padSourceIdx mode s ws is
  | _, _, is => is

/-- The shape of `padFrom`: axes of length `0` are not padded. -/
def padFromShape : Shape → List (Nat × Nat) → Shape
  | n :: s, w :: ws => (if n = 0 then 0 else w.1 + n + w.2) :: padFromShape s ws
  | s, _ => s

theorem padFromShape_eq_padShape : {s : Shape} → {ws : List (Nat × Nat)} → s.length = ws.length →
    (∀ p ∈ s.zip ws, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0)) → padFromShape s ws = padShape s ws
  | [], [], _, _ => rfl
  | n :: s, w :: ws, hl, h => by
    have hw := h (n, w) List.mem_cons_self
    have ih := padFromShape_eq_padShape (s := s) (ws := ws) (by simpa using hl)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [padShape] at ih
    simp only [padFromShape, padShape, List.zip_cons_cons, List.map_cons, ih]
    congr 1
    split <;> simp_all

namespace NDArray

variable {α : Type u} [Storage α]

/-- The multi-index of `a` padded by `widths` of the multi-index `j` of `a`. -/
def padShift (widths : List (Nat × Nat)) (j : List Nat) : List Nat :=
  (widths.zip j).map fun (w, i) => w.1 + i

/-- The multi-index of `a` of a multi-index `i` of `a` padded by `widths` in the mode `constant`,
inside the copy of `a`: each coordinate minus the width before it. -/
def padUnshift : List (Nat × Nat) → List Nat → List Nat
  | w :: ws, i :: is => (i - w.1) :: padUnshift ws is
  | _, _ => []

/-- The multi-index `i` of an array of shape `s` padded by `widths` lies in the copy of the array:
`b ≤ i[d] < b + n` on each axis `d` of length `n` padded by `(b, e)`. -/
def PadInterior : Shape → List (Nat × Nat) → List Nat → Prop
  | n :: s, w :: ws, i :: is => w.1 ≤ i ∧ i < w.1 + n ∧ PadInterior s ws is
  | _, _, _ => True

instance instDecidablePadInterior : (s : Shape) → (ws : List (Nat × Nat)) → (i : List Nat) →
    Decidable (PadInterior s ws i)
  | _ :: s, _ :: ws, _ :: is =>
    have := instDecidablePadInterior s ws is
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | [], _, _ => isTrue trivial
  | _ :: _, [], _ => isTrue trivial
  | _ :: _, _ :: _, [] => isTrue trivial

/-- `padShift` coordinate by coordinate. -/
theorem padShift_cons (w : Nat × Nat) (ws : List (Nat × Nat)) (i : Nat) (is : List Nat) :
    padShift (w :: ws) (i :: is) = (w.1 + i) :: padShift ws is := by
  simp [padShift]

/-- `padShape` axis by axis. -/
theorem padShape_cons (n : Nat) (s : Shape) (w : Nat × Nat) (ws : List (Nat × Nat)) :
    padShape (n :: s) (w :: ws) = (w.1 + n + w.2) :: padShape s ws := by
  simp [padShape]

/-- Inside the copy of `a`, `padUnshift` gives a multi-index of `a`. -/
theorem inBounds_padUnshift : ∀ {s : Shape} {ws : List (Nat × Nat)} {i : List Nat},
    s.length = ws.length → InBounds i (padShape s ws) → PadInterior s ws i →
    InBounds (padUnshift ws i) s
  | [], [], [], _, _, _ => trivial
  | n :: s, w :: ws, k :: is, hl, hi, hp => by
    rw [padShape_cons] at hi
    exact ⟨by have := hp.1; have := hp.2.1; lia, inBounds_padUnshift (by simpa using hl) hi.2 hp.2.2⟩
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, hi, _ => by simp [padShape] at hi
  | _ :: _, _ :: _, [], _, hi, _ => by rw [padShape_cons] at hi; exact hi.elim

/-- Inside the copy of `a`, shifting back the multi-index of `padUnshift` gives the multi-index. -/
theorem padShift_padUnshift : ∀ {s : Shape} {ws : List (Nat × Nat)} {i : List Nat},
    s.length = ws.length → InBounds i (padShape s ws) → PadInterior s ws i →
    padShift ws (padUnshift ws i) = i
  | [], [], [], _, _, _ => rfl
  | n :: s, w :: ws, k :: is, hl, hi, hp => by
    rw [padShape_cons] at hi
    simp only [padUnshift, padShift_cons]
    rw [padShift_padUnshift (by simpa using hl) hi.2 hp.2.2]
    have := hp.1
    congr 1
    lia
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, hi, _ => by simp [padShape] at hi
  | _ :: _, _ :: _, [], _, hi, _ => by rw [padShape_cons] at hi; exact hi.elim

/-- The entries of `a` land inside its copy. -/
theorem padInterior_padShift : ∀ {s : Shape} {ws : List (Nat × Nat)} {j : List Nat},
    s.length = ws.length → InBounds j s → PadInterior s ws (padShift ws j)
  | [], [], [], _, _ => trivial
  | n :: s, w :: ws, k :: is, hl, hj => by
    rw [padShift_cons]
    exact ⟨by lia, by have := hj.1; lia, padInterior_padShift (by simpa using hl) hj.2⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, hj => hj.elim
  | _ :: _, _ :: _, [], _, hj => hj.elim

/-- In the modes other than `constant`, the source multi-index is a multi-index of `a`. -/
theorem inBounds_padSourceIdx (mode : PadMode) : ∀ {s : Shape} {ws : List (Nat × Nat)} {i : List Nat},
    s.length = ws.length → InBounds i (padFromShape s ws) → InBounds (padSourceIdx mode s ws i) s
  | [], [], [], _, _ => trivial
  | n :: s, w :: ws, k :: is, hl, hi => by
    simp only [padFromShape] at hi
    simp only [padSourceIdx]
    refine ⟨?_, inBounds_padSourceIdx mode (by simpa using hl) hi.2⟩
    by_cases hn : n = 0
    · have := hi.1; simp [hn] at this
    · simp only [hn, ↓reduceIte]
      exact padSource_lt mode (by lia) _
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, hi => by simp [padFromShape] at hi
  | _ :: _, _ :: _, [], _, hi => by simp only [padFromShape] at hi; exact hi.elim

theorem forall_of_all_padWidths {s : Shape} {widths : List (Nat × Nat)}
    (h : ((s.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) = true) :
    ∀ p ∈ s.zip widths, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0) := by
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [ne_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

end NDArray

end Numeric
