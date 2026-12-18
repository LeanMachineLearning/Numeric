/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Pad.Defs
public import Numeric.ForLean.List
public import Numeric.NDArray.Split
public import Numeric.Properties.NDArray.Index
import all Numeric.NDArray.Basic
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Index
import all Numeric.NDArray.Split

/-!
# The code of `pad`

`padImpl?` computes `NDArray.pad?` (`Numeric.NDArray.Pad`, where the `@[csimp]` theorem
`pad?_eq_padImpl?` substitutes it): in the mode `constant`, it writes the entries of `a` into `full`
of the value with `setIndex` through one slice per axis (`padConstant`, `padSlices`); in the other
modes, it computes one `take` per axis (`padFrom`), of the positions `padIndices`.
-/

public section

universe u

namespace Numeric

/-- The positions of `a` of the `b + n + e` positions of a padded axis of length `n > 0`. -/
def padIndices (mode : PadMode) (n b e : Nat) : NDArray Int :=
  NDArray.ofArray [b + n + e] (Array.ofFn fun k : Fin (b + n + e) =>
    ((padSource mode n ((k : Nat) - (b : Int)) : Nat) : Int)) (by simp)

theorem padIndices_valid (mode : PadMode) {n : Nat} (hn : 0 < n) (b e : Nat) :
    IndicesIn (padIndices mode n b e) n := by
  intro x hx
  simp only [padIndices, NDArray.toList, NDArray.toArray_ofArray, Array.toList_ofFn,
    List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  have := padSource_lt mode hn ((k : Nat) - (b : Int))
  constructor <;> lia

/-- The resolved index of the entries of `a` in an array padded by `widths`: the slice
`[b, b + n)` of each axis. -/
@[expose] def padSlices (s : Shape) (widths : List (Nat × Nat)) : List AxisSel :=
  (s.zip widths).map fun (n, w) => .range w.1 1 n

theorem outShape_padSlices : {s : Shape} → {widths : List (Nat × Nat)} →
    s.length = widths.length → AxisSel.outShape (padSlices s widths) = s
  | [], [], _ => rfl
  | n :: s, w :: ws, h => by
    have ih := outShape_padSlices (s := s) (widths := ws) (by simpa using h)
    simp only [padSlices] at ih
    simp only [padSlices, List.zip_cons_cons, List.map_cons, AxisSel.outShape, ih]

theorem valid_padSlices : {s : Shape} → {widths : List (Nat × Nat)} →
    s.length = widths.length → AxisSel.Valid (padSlices s widths) (padShape s widths)
  | [], [], _ => trivial
  | n :: s, w :: ws, h => by
    have ih := valid_padSlices (s := s) (widths := ws) (by simpa using h)
    simp only [padSlices, padShape] at ih
    simp only [padSlices, padShape, List.zip_cons_cons, List.map_cons, AxisSel.Valid]
    exact ⟨fun k hk => by constructor <;> lia, ih⟩

namespace NDArray

variable {α : Type u} [Storage α]

/-- `a` padded by `widths` (one pair per axis) with the value `x`. -/
def padConstant (a : NDArray α) (widths : List (Nat × Nat)) (hw : a.ndim = widths.length)
    (x : α) : NDArray α :=
  (full (padShape a.shape widths) x).setIndex (padSlices a.shape widths)
    (by rw [shape_full]; exact valid_padSlices hw)
    a (by rw [outShape_padSlices hw]; exact broadcastsTo_refl _)

/-- Pads the axes `d, d + 1, …` of `a` by `widths` in a mode other than `constant`, one `take` per
axis. An axis of length `0` with nonzero widths is left unchanged (`pad?` rejects it). -/
def padFrom (mode : PadMode) (d : Nat) (a : NDArray α) : List (Nat × Nat) → NDArray α
  | [] => a
  | w :: ws =>
    if h : d < a.ndim ∧ 0 < a.shape.getD d 0 then
      padFrom mode (d + 1)
        (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d h.1 (padIndices_valid mode h.2 _ _)) ws
    else padFrom mode (d + 1) a ws

/-- The code of `pad?`: in the mode `constant`, `full` of the value, where the entries of `a` are
written by `setIndex` (`padConstant`); in the other modes, one `take` per axis (`padFrom`). -/
def padImpl? (a : NDArray α) (widths : List (Nat × Nat)) (mode : PadMode := .constant) (x : α) :
    Option (NDArray α) :=
  if hw : a.ndim = widths.length then
    if mode = .constant then some (a.padConstant widths hw x)
    else if (a.shape.zip widths).all (fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) then
      some (padFrom mode 0 a widths)
    else none
  else none

end NDArray

end Numeric
