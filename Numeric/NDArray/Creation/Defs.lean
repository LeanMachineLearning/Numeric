/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic
public import Numeric.Cast

/-!
# The entries of the creation functions

The definitions that both the specifications of `Numeric.NDArray.Creation` and the theorems about
their code (`Numeric.Properties.NDArray.Creation.Impl`) use: `castIdx`, the conversion of a
position to the element type; `arangeValue` and `linspaceAt`, the entries of `arangeFill` and
`linspace`, as NumPy computes them; and the bounds of the entry of `spreadAlong`
(`spreadAlong_lt`, `spreadAlong_entry_lt`).
-/

@[expose] public section

universe u

namespace Numeric

open Shape

/-- The position `i`, converted to the element type as NumPy converts its C index (`npy_intp`). -/
@[inline] def castIdx {α : Type} [CastTarget α] (i : Nat) : α :=
  CastTarget.ofInt64 (Int64.ofNat i)

/-- The entry `i` of `arangeFill idx n x0 x1`: `x0`, `x1`, then `x0 + idx i * (x1 - x0)`. -/
def arangeValue {α : Type u} [Add α] [Sub α] [Mul α] (idx : Nat → α) (x0 x1 : α)
    (i : Nat) : α :=
  if i = 0 then x0 else if i = 1 then x1 else x0 + idx i * (x1 - x0)

/-! ### Building the entries of `linspace` -/

/-- The entry `i` of `linspace start stop num endpoint`, as NumPy computes it: with
`div = num - 1` (or `num` without the endpoint), `delta = stop - start` and `step = delta / div`,
the entry is `i * step + start`; when `step` is zero (`delta` is tiny), it is
`i / div * delta + start`; when `div ≤ 0`, it is `i * delta + start`. With the endpoint, the last
entry is `stop`. -/
def linspaceAt {α : Type} [CastTarget α] [Add α] [Sub α] [Mul α] [Div α] [BEq α] [Zero α]
    (start stop : α) (num : Nat) (endpoint : Bool) (i : Nat) : α :=
  if endpoint ∧ 1 < num ∧ i + 1 = num then stop
  else
    let div := if endpoint then num - 1 else num
    let delta := stop - start
    if 0 < div then
      let step := delta / castIdx div
      if step == 0 then castIdx i / castIdx div * delta + start
      else castIdx i * step + start
    else castIdx i * delta + start

/-! ### The entries of `spreadAlong` -/

namespace NDArray

variable {α : Type u} [Storage α]

theorem spreadAlong_lt {t : Shape} {ax : Nat} (hax : ax < t.length) {j : List Nat}
    (hj : InBounds j t) : ax < j.length := by
  rw [hj.length_eq]; exact hax

theorem spreadAlong_entry_lt {x : NDArray α} {t : Shape} {ax : Nat} (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) {j : List Nat} (hj : InBounds j t) :
    j[ax]'(spreadAlong_lt hax hj) < x.toArray.size := by
  have := hj.getElem_lt ax (spreadAlong_lt hax hj)
  rw [size_toArray, ← hN]
  exact this

end NDArray

end Numeric
