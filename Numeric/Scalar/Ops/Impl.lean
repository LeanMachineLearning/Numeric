/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Scalar.Float

/-!
# The code of `sign`, `clip`, `floor_divide` and `remainder`

The comparisons of `Scalar.sign` and `Scalar.clip` (`Numeric.Scalar.Ops`) depend on the data, so that
branches on them are often mispredicted. Their twins `signImpl` and `clipImpl` compute every
candidate first and select one with `selectLt`, `selectEq` and `selectLeOrNaN`: these are not
inlined by Lean, so that their arguments are computed before them, and the C compiler compiles them,
once specialized for the element type, to selects without branches.

The twins `Float.floorDivideImpl` and `Float.remainderImpl` (and those of `Float32`) compute the
quotient and the remainder of `Numeric.Float.divmod` separately, without the pairs that `divmod`
allocates, with boxed floats, at every call.
-/

@[expose] public section

universe u

namespace Numeric

namespace Scalar

variable {α : Type u}

/-- `x` if `u < v`, otherwise `y`, computed after its arguments (`signImpl`). -/
@[noinline, specialize] def selectLt [LT α] [DecidableLT α] (u v x y : α) : α :=
  if u < v then x else y

/-- `x` if `u == v`, otherwise `y`, computed after its arguments (`signImpl`). -/
@[noinline, specialize] def selectEq [BEq α] (u v x y : α) : α :=
  if u == v then x else y

/-- `x` if `lo ≤ x` or `x` is NaN (`!(x == x)`), otherwise `lo`: one step of `clip`, computed after
its arguments (`clipImpl`). -/
@[noinline, specialize] def selectLeOrNaN [LE α] [DecidableLE α] [BEq α] (lo x : α) : α :=
  if decide (lo ≤ x) || !(x == x) then x else lo

/-- The code of `sign`: the candidates are computed first, then selected without branches. -/
@[specialize] def signImpl [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] [Neg α] (x : α) :
    α :=
  selectLt 0 x 1 (selectLt x 0 (-1) (selectEq x 0 0 x))

/-- The code of `clip`: the two steps select without branches. -/
@[specialize] def clipImpl [LE α] [DecidableLE α] [BEq α] (x lo hi : α) : α :=
  let m := selectLeOrNaN lo x
  if decide (m ≤ hi) || !(m == m) then m else hi

end Scalar

/-- The code of `Float.floorDivide`: the quotient of `Float.divmod` alone. -/
def Float.floorDivideImpl (a b : _root_.Float) : _root_.Float :=
  let m := Float.fmod a b
  if b == 0 then a / b
  else
    let d := (a - m) / b
    let d := if !(m == 0) && decide (b < 0) != decide (m < 0) then d - 1 else d
    if !(d == 0) then
      let f := d.floor
      if 0.5 < d - f then f + 1 else f
    else Float.copysign 0 (a / b)

/-- The code of `Float.remainder`: the remainder of `Float.divmod` alone. -/
def Float.remainderImpl (a b : _root_.Float) : _root_.Float :=
  let m := Float.fmod a b
  if b == 0 then m
  else if !(m == 0) then
    if decide (b < 0) != decide (m < 0) then m + b else m
  else Float.copysign 0 b

/-- The code of `Float32.floorDivide`: the quotient of `Float32.divmod` alone. -/
def Float32.floorDivideImpl (a b : _root_.Float32) : _root_.Float32 :=
  let m := Float32.fmod a b
  if b == 0 then a / b
  else
    let d := (a - m) / b
    let d := if !(m == 0) && decide (b < 0) != decide (m < 0) then d - 1 else d
    if !(d == 0) then
      let f := d.floor
      if 0.5 < d - f then f + 1 else f
    else Float32.copysign 0 (a / b)

/-- The code of `Float32.remainder`: the remainder of `Float32.divmod` alone. -/
def Float32.remainderImpl (a b : _root_.Float32) : _root_.Float32 :=
  let m := Float32.fmod a b
  if b == 0 then m
  else if !(m == 0) then
    if decide (b < 0) != decide (m < 0) then m + b else m
  else Float32.copysign 0 b

end Numeric
