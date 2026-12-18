/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

/-!
# The code of the floating-point functions

Twins of functions on `Float` and `Float32`, which the `@[csimp]` theorems of
`Numeric.Scalar.Float` substitute in compiled code:

* `isNaNImpl`, `isInfImpl` and `isFiniteImpl` compute core's `isNaN`, `isInf` and `isFinite` with
  comparisons, which the C compiler inlines, where core calls functions of Lean's runtime.
* `truncImpl` computes `Numeric.Float.trunc` (and `Numeric.Float32.trunc`) without a branch on the
  sign of its argument: it computes both roundings, then selects one with `selectLt`, which is not
  inlined, so that the C compiler compiles its comparison to a select and cannot move the roundings
  back into branches.
-/

@[expose] public section

namespace Numeric

namespace Float

/-- `Float.isNaN`, as a comparison: NaN is the only float that is not `==` to itself. -/
@[inline] def isNaNImpl (x : _root_.Float) : Bool := !(x == x)

/-- `Float.isInf`, as comparisons with the two infinities. -/
@[inline] def isInfImpl (x : _root_.Float) : Bool := x == _root_.Float.inf || x == -_root_.Float.inf

/-- `Float.isFinite`, as comparisons with the two infinities: NaN compares with nothing. -/
@[inline] def isFiniteImpl (x : _root_.Float) : Bool :=
  decide (-_root_.Float.inf < x) && decide (x < _root_.Float.inf)

/-- `x` if `u < v`, otherwise `y`. It is not inlined, so that its arguments are computed before it is
called, and its comparison compiles to a select without a branch, which the C compiler does not
turn back into a branch around the computations of `x` and `y` (`truncImpl`). -/
@[noinline] def selectLt (u v x y : _root_.Float) : _root_.Float := if u < v then x else y

/-- The code of `trunc`: both roundings, then a select on the sign, without a branch. It is inlined
where it is used, so that `selectLt` stays a call to this module. -/
@[inline] def truncImpl (x : _root_.Float) : _root_.Float := selectLt x 0 x.ceil x.floor

end Float

namespace Float32

/-- `Float32.isNaN`, as a comparison: NaN is the only `Float32` that is not `==` to itself. -/
@[inline] def isNaNImpl (x : _root_.Float32) : Bool := !(x == x)

/-- `Float32.isInf`, as comparisons with the two infinities. -/
@[inline] def isInfImpl (x : _root_.Float32) : Bool := x == _root_.Float32.inf || x == -_root_.Float32.inf

/-- `Float32.isFinite`, as comparisons with the two infinities: NaN compares with nothing. -/
@[inline] def isFiniteImpl (x : _root_.Float32) : Bool :=
  decide (-_root_.Float32.inf < x) && decide (x < _root_.Float32.inf)

/-- `x` if `u < v`, otherwise `y`, as `Numeric.Float.selectLt`: not inlined, so that its arguments
are computed before it is called and its comparison compiles to a select. -/
@[noinline] def selectLt (u v x y : _root_.Float32) : _root_.Float32 := if u < v then x else y

/-- The code of `trunc`: both roundings, then a select on the sign, without a branch. -/
@[inline] def truncImpl (x : _root_.Float32) : _root_.Float32 := selectLt x 0 x.ceil x.floor

end Float32

end Numeric
