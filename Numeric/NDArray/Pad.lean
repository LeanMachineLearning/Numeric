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
public import Numeric.NDArray.Pad.Impl
import all Numeric.NDArray.Pad.Impl
import Numeric.Properties.NDArray.Pad.Impl

/-!
# `pad`

NumPy's `pad(a, pad_width, mode)`, with `b` entries before and `e` entries after the entries of each
axis, for the modes `constant` (with a scalar value), `edge`, `reflect`, `symmetric` and `wrap`.

* In the mode `constant`, the entry at `i` is the entry of `a` at `padUnshift widths i` inside the
  copy of `a` (`PadInterior`), and the value outside.
* In the other modes, every entry of the result is an entry of `a`: along each axis, the position
  `p` (counted from the first entry of `a`, negative before it) comes from the position
  `padSource mode n p` of `a` (`padSourceIdx`). `reflect` and `symmetric` extend `a` periodically,
  with periods `2n - 2` and `2n`, as NumPy's repeated reflections do when the padding is longer than
  the axis.

`pad?` is this specification, an `ofFn` or a `gather`. Its code, `padImpl?` in
`Numeric.NDArray.Pad.Impl` (substituted by the `@[csimp]` theorem `pad?_eq_padImpl?`), writes the
entries of `a` into `full` of the value with `setIndex` through one slice per axis (`padConstant`) in
the mode `constant`, and computes one `take` per axis (`padFrom`) in the other modes.
`getElem_padConstant` and `padFrom_spec` (`Numeric.Properties.NDArray.Pad.Impl`) give their entries.
The definitions that the specification and the code share are in `Numeric.NDArray.Pad.Defs`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `pad(a, pad_width, mode)` with the widths `(before, after)` of each axis and, in the mode
`constant`, the value `x`. In the mode `constant`, the entry at `i` is the entry of `a` at
`padUnshift widths i` inside the copy of `a` (`PadInterior`), and `x` outside; in the other modes,
the entry at `i` is the entry of `a` at `padSourceIdx mode a.shape widths i`. `none` where NumPy
raises: not one pair of widths per axis, or a nonzero width on an axis of length `0` in a mode other
than `constant`. This is the specification; the code is `padImpl?` (`pad?_eq_padImpl?`). -/
@[expose] noncomputable def pad? (a : NDArray α) (widths : List (Nat × Nat))
    (mode : PadMode := .constant) (x : α) : Option (NDArray α) :=
  if hw : a.ndim = widths.length then
    if mode = .constant then
      some (ofFn (padShape a.shape widths) fun i hi =>
        if hp : PadInterior a.shape widths i then a[padUnshift widths i]'(inBounds_padUnshift hw hi hp)
        else x)
    else if hz : ((a.shape.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) then
      some (a.gather (padShape a.shape widths) (padSourceIdx mode a.shape widths) fun _ hi =>
        inBounds_padSourceIdx mode hw (by rwa [padFromShape_eq_padShape hw (forall_of_all_padWidths hz)]))
    else none
  else none

/-- The code of `pad?` computes `pad?`. -/
@[csimp] theorem pad?_eq_padImpl? : @pad? = @padImpl? := by
  funext α _ a widths mode x
  unfold pad? padImpl?
  by_cases hw : a.ndim = widths.length
  · simp only [hw, ↓reduceDIte]
    by_cases hm : mode = .constant
    · subst hm
      simp only [↓reduceIte, Option.some.injEq]
      refine NDArray.ext (shape_padConstant a widths hw x).symm fun i hi _ => ?_
      rw [getElem_padConstant]
      simp only [getElem_ofFn]
    · simp only [hm, ↓reduceIte]
      by_cases hz : ((a.shape.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) = true
      · simp only [hz, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
        obtain ⟨hs, hg⟩ := padFrom_spec mode widths 0 a (by simp [hw])
        refine NDArray.ext ?_ fun i hi hi' => ?_
        · rw [hs]
          simpa using (padFromShape_eq_padShape hw (forall_of_all_padWidths hz)).symm
        · obtain ⟨h, e⟩ := hg i hi'
          simp only [List.take_zero, List.drop_zero, List.nil_append] at h e
          rw [e]
          simp only [getElem_gather]
      · simp only [hz, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · simp only [hw, ↓reduceDIte]

end NDArray

end Numeric
