/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Pad
public import Numeric.Properties.NDArray.AdvancedIndex
import all Numeric.NDArray.Pad
import all Numeric.NDArray.Pad.Impl
public import Numeric.Properties.NDArray.Pad.Impl
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Index

/-!
# Properties of `Numeric.NDArray.Pad`

* `pad?_spec` (and `padFrom_spec`, in `Numeric.NDArray.Pad`): in the modes other than `constant`,
  the entry of the padded array at `j` is the entry of `a` at `padSourceIdx`: coordinate `i` of an
  axis of length `n > 0` padded by `(b, e)` comes from coordinate `padSource mode n (i - b)`.
* `getElem_padConstant` (in `Numeric.NDArray.Pad`, which needs it for the `@[csimp]` theorem of
  `pad?`): in the mode `constant`, the entry at `j` is the entry of `a` at `j - b` (`padUnshift`) if
  `j` lies in the slices `[b, b + n)` (`PadInterior`), and the value otherwise.
* `isSome_pad?`: `pad?` succeeds exactly with one pair of widths per axis and, in the modes other
  than `constant`, no nonzero width on an axis of length `0`; `shape_of_pad?_eq_some`,
  `getElem_of_pad?_eq_some` and `getElem_of_pad?_constant_eq_some` give its result.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- `pad` in a mode other than `constant`: the shape `padShape`, and the entry at `j` is the entry
of `a` at `padSourceIdx`. -/
theorem pad?_spec (a : NDArray α) {widths : List (Nat × Nat)} {mode : PadMode} (x : α)
    (hm : mode ≠ .constant) (hw : a.ndim = widths.length)
    (hz : ∀ p ∈ a.shape.zip widths, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0)) :
    ∃ r, a.pad? widths mode x = some r ∧ r.shape = padShape a.shape widths ∧
      ∀ (j : List Nat) (hj : InBounds j r.shape),
        ∃ h, r[j] = a[padSourceIdx mode a.shape widths j]'h := by
  have hall : ((a.shape.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rcases hz p hp with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  refine ⟨padFrom mode 0 a widths, by
    rw [pad?_eq_padImpl?]; unfold padImpl?; simp only [hw, ↓reduceDIte, hm, ↓reduceIte, hall], ?_, ?_⟩
  · obtain ⟨hs, -⟩ := padFrom_spec mode widths 0 a (by simp [hw])
    rw [hs]
    simpa using padFromShape_eq_padShape hw hz
  · intro j hj
    obtain ⟨-, hg⟩ := padFrom_spec mode widths 0 a (by simp [hw])
    obtain ⟨h, e⟩ := hg j hj
    simp only [List.take_zero, List.drop_zero, List.nil_append] at h e
    exact ⟨h, e⟩

/-- In the mode `constant`, `pad?` is `padConstant`. -/
theorem pad?_constant (a : NDArray α) (widths : List (Nat × Nat)) (x : α)
    (hw : a.ndim = widths.length) :
    a.pad? widths .constant x = some (a.padConstant widths hw x) := by
  rw [pad?_eq_padImpl?]
  simp [padImpl?, hw]

/-- `pad?` fails without one pair of widths per axis. -/
theorem pad?_eq_none_of_length (a : NDArray α) (widths : List (Nat × Nat)) (mode : PadMode) (x : α)
    (hw : a.ndim ≠ widths.length) : a.pad? widths mode x = none := by
  simp [pad?, hw]

/-- `pad?` succeeds exactly with one pair of widths per axis and, in a mode other than `constant`,
no nonzero width on an axis of length `0`. -/
theorem isSome_pad? (a : NDArray α) (widths : List (Nat × Nat)) (mode : PadMode) (x : α) :
    (a.pad? widths mode x).isSome ↔ a.ndim = widths.length ∧
      (mode = .constant ∨ ∀ p ∈ a.shape.zip widths, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0)) := by
  unfold pad?
  split
  · rename_i hw
    split
    · rename_i hm; simp [hw, hm]
    · rename_i hm
      simp only [hw, hm, false_or, true_and]
      split
      · rename_i hall
        simp only [Option.isSome_some, true_iff]
        intro p hp
        have := List.all_eq_true.1 hall p hp
        simp only [ne_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this
      · rename_i hall
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hz
        apply hall
        rw [List.all_eq_true]
        intro p hp
        rcases hz p hp with h | ⟨h1, h2⟩
        · simp [h]
        · simp [h1, h2]
  · rename_i hw; simp [hw]

/-- The result of a successful `pad?` has the shape `padShape`: each axis of length `n` padded by
`(b, e)` has length `b + n + e`. -/
theorem shape_of_pad?_eq_some {a r : NDArray α} {widths : List (Nat × Nat)} {mode : PadMode} {x : α}
    (h : a.pad? widths mode x = some r) : r.shape = padShape a.shape widths := by
  obtain ⟨hw, hc⟩ := (isSome_pad? a widths mode x).1 (by rw [h]; rfl)
  by_cases hm : mode = .constant
  · subst hm
    rw [pad?_constant a widths x hw, Option.some.injEq] at h
    rw [← h, shape_padConstant]
  · have hz := hc.resolve_left hm
    obtain ⟨r', hr', hs, -⟩ := pad?_spec a x hm hw hz
    rw [h, Option.some.injEq] at hr'
    rw [hr', hs]

/-- The entry at `j` of a successful `pad?` in a mode other than `constant`: the entry of `a` at
`padSourceIdx` (coordinate `i` of an axis of length `n` padded by `(b, e)` comes from coordinate
`padSource mode n (i - b)`). -/
theorem getElem_of_pad?_eq_some {a r : NDArray α} {widths : List (Nat × Nat)} {mode : PadMode}
    {x : α} (h : a.pad? widths mode x = some r) (hm : mode ≠ .constant) (j : List Nat)
    (hj : InBounds j r.shape) :
    r[j] = a[padSourceIdx mode a.shape widths j]'(by
      obtain ⟨hw, hc⟩ := (isSome_pad? a widths mode x).1 (by rw [h]; rfl)
      refine inBounds_padSourceIdx mode hw ?_
      rw [padFromShape_eq_padShape hw (hc.resolve_left hm), ← shape_of_pad?_eq_some h]
      exact hj) := by
  obtain ⟨hw, hc⟩ := (isSome_pad? a widths mode x).1 (by rw [h]; rfl)
  obtain ⟨r', hr', -, hg⟩ := pad?_spec a x hm hw (hc.resolve_left hm)
  rw [h, Option.some.injEq] at hr'
  subst hr'
  obtain ⟨_, e⟩ := hg j hj
  exact e

/-- The entry at `i` of a successful `pad?` in the mode `constant`: the entry of `a` at
`padUnshift widths i` inside the copy of `a`, and `x` outside. -/
theorem getElem_of_pad?_constant_eq_some {a r : NDArray α} {widths : List (Nat × Nat)} {x : α}
    (h : a.pad? widths .constant x = some r) (i : List Nat) (hi : InBounds i r.shape) :
    r[i] = if hp : PadInterior a.shape widths i then
        a[padUnshift widths i]'(inBounds_padUnshift
          ((isSome_pad? a widths .constant x).1 (by rw [h]; rfl)).1
          (shape_of_pad?_eq_some h ▸ hi) hp)
      else x := by
  have hw := ((isSome_pad? a widths .constant x).1 (by rw [h]; rfl)).1
  rw [pad?_constant a widths x hw, Option.some.injEq] at h
  subst h
  exact getElem_padConstant ..

end NDArray

end Numeric
