/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Split
public import Numeric.Spec.NDArray.Index
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Index
import all Numeric.NDArray.Split

/-!
# `pad`

NumPy's `pad(a, pad_width, mode)`, with `b` entries before and `e` entries after the entries of each
axis, for the modes `constant` (with a scalar value), `edge`, `reflect`, `symmetric` and `wrap`.

* In the mode `constant`, the result is `full` of the value, where the entries of `a` are written by
  `setIndex` through one slice per axis.
* In the other modes, every entry of the result is an entry of `a`: along each axis, the position
  `p` (counted from the first entry of `a`, negative before it) comes from the position
  `padSource mode n p` of `a`, and the result is computed by one `take` per axis. `reflect` and
  `symmetric` extend `a` periodically, with periods `2n - 2` and `2n`, as NumPy's repeated
  reflections do when the padding is longer than the axis.
-/

public section

universe u

namespace Numeric

/-- The modes of `pad`. -/
inductive PadMode where
  | constant | edge | reflect | symmetric | wrap
deriving DecidableEq, Repr

/-- The position of `a`, along an axis of length `n > 0`, of the position `p` of the padded axis
counted from the first entry of `a` (`padSource_lt`). Not used for `constant`. -/
@[expose] def padSource (mode : PadMode) (n : Nat) (p : Int) : Nat :=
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

/-- The positions of `a` of the `b + n + e` positions of a padded axis of length `n > 0`. -/
@[expose] def padIndices (mode : PadMode) (n b e : Nat) : NDArray Int :=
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

/-- The shape of `a` padded by `widths`. -/
@[expose] def padShape (s : Shape) (widths : List (Nat × Nat)) : Shape :=
  (s.zip widths).map fun (n, w) => w.1 + n + w.2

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

/-- NumPy's `pad(a, pad_width, mode)` with the widths `(before, after)` of each axis and, in the mode
`constant`, the value `x`. `none` where NumPy raises: not one pair of widths per axis, or a nonzero
width on an axis of length `0` in a mode other than `constant`. -/
def pad? (a : NDArray α) (widths : List (Nat × Nat)) (mode : PadMode := .constant) (x : α) :
    Option (NDArray α) :=
  if hw : a.ndim = widths.length then
    if mode = .constant then some (a.padConstant widths hw x)
    else if (a.shape.zip widths).all (fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) then
      some (padFrom mode 0 a widths)
    else none
  else none

end NDArray

end Numeric
