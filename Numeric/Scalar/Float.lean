/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne

The functions `logaddexp`, `divmod`, `floorDivide` and `remainder` of this file are translated to
Lean from NumPy 2.5.5 and modified. The original code is in
`numpy/_core/src/npymath/npy_math_internal.h.src`, which this notice covers:
Copyright (c) 2005-2025, NumPy Developers. All rights reserved.
It is released under the BSD 3-Clause license, reproduced in the file LICENSES/NumPy.txt.

The code of `divmod` in NumPy is itself mostly copied from CPython 3.5 (`float_divmod`, in
`Objects/floatobject.c`), with the notice:
Copyright (c) 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014,
2015 Python Software Foundation; All Rights Reserved
It is released under the PSF License Agreement, reproduced in the file LICENSES/CPython.txt. NumPy
returns `a / b` and `fmod a b` for `b = 0`, where CPython raises an error. The Lean version returns
the quotient and the remainder as a pair, and calls the `fmod` of this file.
-/
module

/-!
# Floating-point functions missing from Lean core

Lean core binds most of the C library's functions on `Float` and `Float32` (`sin`, `exp`, `log`,
`floor`, `pow`, …). This file implements in Lean the ones that NumPy's elementwise functions also
need: `signbit`, `copysign`, `nextafter`, `trunc`, `rint` (rounding half to even), `fmod`, `expm1`,
`log1p`, `hypot`, `logaddexp`, and NumPy's `floor_divide` and `remainder` on floats. They live in the
namespaces `Numeric.Float` and `Numeric.Float32`, so that they cannot clash with functions that Lean
core may add later.

* `signbit`, `copysign`, `nextafter`, `trunc`, `rint` and `fmod` are exact: they compute the same
  result as the C library, from the bits of the arguments or with operations that do not round.
* `expm1`, `log1p` and `hypot` on `Float` are computed from `exp`, `log`, `sqrt` and `fma` with
  corrections. They are within one or two units in the last place of the correctly rounded result,
  but can differ from the C library's in the last bit. The `Float32` versions compute in `Float` and
  round once.
* `logaddexp`, `floorDivide` and `remainder` follow NumPy's C code (`npy_logaddexp`, `npy_divmod`)
  operation by operation.

In Lean's model of floating-point numbers there is a single NaN: `Float.toBits` and `Float.ofBits`
send every NaN to the same bits, with the sign bit clear. So `signbit` is false on every NaN, and
`copysign x y` is positive when `y` is NaN. NumPy keeps the sign bit of NaNs: there `signbit` of a
negative NaN is true.
-/

@[expose] public section

namespace Numeric

namespace Float

/-- `2 ^ 52`: from there on, every float is an integer. -/
def twoPow52 : _root_.Float := _root_.Float.ofBits 0x4330000000000000

/-- `log 2`, rounded to the nearest float. -/
def logTwo : _root_.Float := _root_.Float.ofBits 0x3FE62E42FEFA39EF

/-- Whether the sign bit of `x` is set: true for negative numbers and `-0.0`. False on NaN, since
Lean has a single NaN, whose sign bit is clear. -/
def signbit (x : _root_.Float) : Bool := x.toBits >>> 63 == 1

/-- `x` with the sign bit of `y`, as C's `copysign`. The sign bit of NaN is clear. -/
def copysign (x y : _root_.Float) : _root_.Float :=
  .ofBits ((x.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (y.toBits &&& 0x8000000000000000))

/-- The float next to `x` in the direction of `y`, as C's `nextafter`: NaN if `x` or `y` is NaN, `y`
if `x == y`, and otherwise the neighbor of `x` towards `y`. -/
def nextafter (x y : _root_.Float) : _root_.Float :=
  if x.isNaN || y.isNaN then x + y
  else if x == y then y
  else if x == 0 then copysign (.ofBits 1) y
  -- Away from zero, the bits of the magnitude go up by one; towards zero, down by one.
  else if decide (x < y) == decide (0 < x) then .ofBits (x.toBits + 1)
  else .ofBits (x.toBits - 1)

/-- Rounds towards zero, as C's `trunc`. -/
def trunc (x : _root_.Float) : _root_.Float :=
  if x < 0 then x.ceil else x.floor

/-- Rounds to the nearest integer, half to even, as C's `rint` in the default rounding mode. This
is NumPy's `round` with `decimals = 0`; Lean core's `Float.round` rounds half away from zero.

Below `2 ^ 52`, adding `2 ^ 52` to `|x|` rounds it to an integer, half to even, and subtracting
`2 ^ 52` back is exact. -/
def rint (x : _root_.Float) : _root_.Float :=
  let a := x.abs
  if a < twoPow52 then copysign ((a + twoPow52) - twoPow52) x else x

/-- The integer significand and the exponent of a finite float: `|x| = m * 2 ^ e`. -/
def decompose (x : _root_.Float) : Nat × Int :=
  let b := x.toBits
  let e := ((b >>> 52) &&& 0x7FF).toNat
  let f := (b &&& 0xFFFFFFFFFFFFF).toNat
  if e = 0 then (f, -1074) else (f + 2 ^ 52, (e : Int) - 1075)

/-- The float `± m * 2 ^ e`, negative if `neg`, when this number is a float: the result is exact.
Otherwise, the bits of `m` that do not fit are dropped. -/
def ofExact (neg : Bool) (m : Nat) (e : Int) : _root_.Float :=
  let sign : UInt64 := if neg then 0x8000000000000000 else 0
  let shift (m : Nat) (k : Int) : Nat := if 0 ≤ k then m <<< k.toNat else m >>> (-k).toNat
  if m = 0 then .ofBits sign
  else
    let top := (m.log2 : Int) + e
    if -1022 ≤ top then
      -- Normal: the significand has 53 bits, the leading one is implicit.
      let frac := shift m ((52 : Int) - m.log2) - 2 ^ 52
      .ofBits (sign ||| ((top + 1023).toNat.toUInt64 <<< 52) ||| frac.toUInt64)
    else
      -- Subnormal: the significand is `|x| / 2 ^ (-1074)`.
      .ofBits (sign ||| (shift m (e + 1074)).toUInt64)

/-- The remainder of `x / y` rounded towards zero, as C's `fmod`: `x - n * y` for the integer `n`
nearest `x / y` towards zero. It has the sign of `x`, and it is computed exactly, on the integer
significands. NaN if `x` is infinite or `y` is zero; `x` if `y` is infinite. -/
def fmod (x y : _root_.Float) : _root_.Float :=
  if x.isNaN || y.isNaN || x.isInf || y == 0 then _root_.Float.nan
  else if y.isInf then x
  else
    let (mx, ex) := decompose x
    let (my, ey) := decompose y
    let e := min ex ey
    let r := (mx <<< (ex - e).toNat) % (my <<< (ey - e).toNat)
    ofExact (signbit x) r e

/-- `exp x - 1`, accurate also for `x` near `0`.

Computed from `u = exp x` as `(u - 1) - u * (log u - x)`, a Newton step that corrects the rounding
error of `u`. Within one or two units in the last place of the correctly rounded result; it may
differ from the C library's `expm1` in the last bit. -/
def expm1 (x : _root_.Float) : _root_.Float :=
  let u := x.exp
  if u == 1 then x
  else if u.isInf then u
  else
    let um1 := u - 1
    if um1 == -1 then um1 else um1 - u * (u.log - x)

/-- `log (1 + x)`, accurate also for `x` near `0`.

Computed from `u = 1 + x` as `log u - ((u - 1) - x) / u`, which corrects the rounding error of `u`.
Within one or two units in the last place of the correctly rounded result; it may differ from the C
library's `log1p` in the last bit. -/
def log1p (x : _root_.Float) : _root_.Float :=
  let u := 1 + x
  if u == 1 then x
  else if u.isInf || u ≤ 0 then u.log
  else u.log - ((u - 1) - x) / u

/-- `sqrt (x ^ 2 + y ^ 2)` without undue overflow or underflow, as C's `hypot`: infinite if `x` or
`y` is infinite, even if the other one is NaN.

After scaling by a power of two, the square root of `x ^ 2 + y ^ 2` computed with `fma` gets one
Newton step whose residual is computed exactly with `fma` (C. F. Borges, *An improved algorithm
for hypot(a, b)*, 2019). The result is within one unit in the last place of the correctly rounded
result, and may differ from the C library's `hypot` in the last bit. -/
def hypot (x y : _root_.Float) : _root_.Float :=
  let a := x.abs
  let b := y.abs
  if a.isInf || b.isInf then _root_.Float.inf
  else if a.isNaN || b.isNaN then a + b
  else
    let (a, b) := if a < b then (b, a) else (a, b)
    -- Now `b ≤ a`. If `b / a < 2 ^ -30`, the result rounds to `a`.
    if b == 0 || .ofBits 0x41D0000000000000 * b < a then a
    else
      -- Scale by `2 ^ -600` if `a > 2 ^ 500`, by `2 ^ 600` if `b < 2 ^ -500`.
      let s : _root_.Float :=
        if .ofBits 0x5F30000000000000 < a then .ofBits 0x1A70000000000000
        else if b < .ofBits 0x20B0000000000000 then .ofBits 0x6570000000000000
        else 1
      let a := a * s
      let b := b * s
      let h := (a.fma a (b * b)).sqrt
      let hSq := h * h
      let aSq := a * a
      -- `h ^ 2 - a ^ 2 - b ^ 2`: `hSq - aSq` is exact since `aSq ≤ hSq ≤ 2 aSq`.
      let e := (-b).fma b (hSq - aSq) + h.fma h (-hSq) - a.fma a (-aSq)
      (h - e / (2 * h)) / s

/-- `log (exp x + exp y)`, as NumPy's `npy_logaddexp`: `x + log1p (exp (y - x))` for `x > y`.

When the result is much smaller than `x`, the addition cancels, and a difference in the last bit of
`log1p` with the C library's makes the result differ from NumPy's in many bits; both are then within
a few units in the last place of `x`. -/
def logaddexp (x y : _root_.Float) : _root_.Float :=
  if x == y then x + logTwo
  else
    let t := x - y
    if 0 < t then x + log1p (-t).exp
    else if t ≤ 0 then y + log1p t.exp
    else t

/-- NumPy's `npy_divmod`: the floor of `a / b` and the remainder with the sign of `b`, computed from
`fmod a b` as NumPy does. For `b = 0`, both are what NumPy returns: `a / b` and `fmod a b`. -/
def divmod (a b : _root_.Float) : _root_.Float × _root_.Float :=
  let m := fmod a b
  if b == 0 then (a / b, m)
  else
    let d := (a - m) / b
    let (m, d) :=
      if !(m == 0) then
        if decide (b < 0) != decide (m < 0) then (m + b, d - 1) else (m, d)
      else (copysign 0 b, d)
    let q :=
      if !(d == 0) then
        let f := d.floor
        if 0.5 < d - f then f + 1 else f
      else copysign 0 (a / b)
    (q, m)

/-- NumPy's `floor_divide` on floats: the floor of `a / b`, as `npy_floor_divide`. -/
def floorDivide (a b : _root_.Float) : _root_.Float := (divmod a b).1

/-- NumPy's `remainder` on floats: `a - floorDivide a b * b`, with the sign of `b`, as
`npy_remainder`. -/
def remainder (a b : _root_.Float) : _root_.Float := (divmod a b).2

end Float

namespace Float32

/-- `2 ^ 23`: from there on, every `Float32` is an integer. -/
def twoPow23 : _root_.Float32 := _root_.Float32.ofBits 0x4B000000

/-- `log 2`, rounded to the nearest `Float32`. -/
def logTwo : _root_.Float32 := _root_.Float32.ofBits 0x3F317218

/-- Whether the sign bit of `x` is set. -/
def signbit (x : _root_.Float32) : Bool := x.toBits >>> 31 == 1

/-- `x` with the sign bit of `y`, as C's `copysignf`. -/
def copysign (x y : _root_.Float32) : _root_.Float32 :=
  .ofBits ((x.toBits &&& 0x7FFFFFFF) ||| (y.toBits &&& 0x80000000))

/-- The `Float32` next to `x` in the direction of `y`, as C's `nextafterf`. -/
def nextafter (x y : _root_.Float32) : _root_.Float32 :=
  if x.isNaN || y.isNaN then x + y
  else if x == y then y
  else if x == 0 then copysign (.ofBits 1) y
  else if decide (x < y) == decide (0 < x) then .ofBits (x.toBits + 1)
  else .ofBits (x.toBits - 1)

/-- Rounds towards zero, as C's `truncf`. -/
def trunc (x : _root_.Float32) : _root_.Float32 :=
  if x < 0 then x.ceil else x.floor

/-- Rounds to the nearest integer, half to even, as C's `rintf`. -/
def rint (x : _root_.Float32) : _root_.Float32 :=
  let a := x.abs
  if a < twoPow23 then copysign ((a + twoPow23) - twoPow23) x else x

/-- C's `fmodf`, computed exactly in `Float`: the remainder of two `Float32`s is a `Float32`. -/
def fmod (x y : _root_.Float32) : _root_.Float32 :=
  (Float.fmod x.toFloat y.toFloat).toFloat32

/-- `exp x - 1`, computed in `Float` and rounded. -/
def expm1 (x : _root_.Float32) : _root_.Float32 := (Float.expm1 x.toFloat).toFloat32

/-- `log (1 + x)`, computed in `Float` and rounded. -/
def log1p (x : _root_.Float32) : _root_.Float32 := (Float.log1p x.toFloat).toFloat32

/-- `sqrt (x ^ 2 + y ^ 2)`, computed in `Float`, where the squares are exact, and rounded. -/
def hypot (x y : _root_.Float32) : _root_.Float32 :=
  if x.isInf || y.isInf then _root_.Float32.inf
  else
    let a := x.toFloat
    let b := y.toFloat
    (a * a + b * b).sqrt.toFloat32

/-- `log (exp x + exp y)`, as NumPy's `npy_logaddexpf`, in `Float32` arithmetic. As for
`Float.logaddexp`, the result can differ from NumPy's in many bits when the addition cancels. -/
def logaddexp (x y : _root_.Float32) : _root_.Float32 :=
  if x == y then x + logTwo
  else
    let t := x - y
    if 0 < t then x + log1p (-t).exp
    else if t ≤ 0 then y + log1p t.exp
    else t

/-- NumPy's `npy_divmodf`, as `Float.divmod`. -/
def divmod (a b : _root_.Float32) : _root_.Float32 × _root_.Float32 :=
  let m := fmod a b
  if b == 0 then (a / b, m)
  else
    let d := (a - m) / b
    let (m, d) :=
      if !(m == 0) then
        if decide (b < 0) != decide (m < 0) then (m + b, d - 1) else (m, d)
      else (copysign 0 b, d)
    let q :=
      if !(d == 0) then
        let f := d.floor
        if 0.5 < d - f then f + 1 else f
      else copysign 0 (a / b)
    (q, m)

/-- NumPy's `floor_divide` on `Float32`. -/
def floorDivide (a b : _root_.Float32) : _root_.Float32 := (divmod a b).1

/-- NumPy's `remainder` on `Float32`. -/
def remainder (a b : _root_.Float32) : _root_.Float32 := (divmod a b).2

end Float32

/-! ### Constants -/

/-! The constants of the array API standard, as NumPy defines them: `Constants.pi` is `np.pi`,
`Constants.e` is `np.e`. They live in a namespace of their own so that `open Numeric` does not bind
`e`. -/

namespace Constants

/-- `np.pi`: the float64 nearest to π. -/
def pi : _root_.Float := 3.141592653589793

/-- `np.e`: the float64 nearest to e. -/
def e : _root_.Float := 2.718281828459045

/-- `np.inf`: positive infinity. -/
def inf : _root_.Float := _root_.Float.inf

/-- `np.nan`: NaN. -/
def nan : _root_.Float := _root_.Float.nan

end Constants

end Numeric
