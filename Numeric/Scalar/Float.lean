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

public import Numeric.Scalar.Float.Impl
import Numeric.ForLean.Float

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
* `hypot` is the C library's bit for bit: on `Float`, C. F. Borges's corrected algorithm (*An
  improved algorithm for hypot(a, b)*, ACM TOMS 2021), with the order of operations and the
  thresholds tuned against NumPy's outputs; on `Float32`, computed in `Float` and rounded once.
* `expm1` and `log1p` on `Float` use classical argument reductions (J.-M. Muller, *Elementary
  Functions*) evaluated in double-double arithmetic: they are correctly rounded except in rare hard
  cases. The C library's are not correctly rounded, so they differ from NumPy's in the last bit for
  a few arguments in a hundred (never by more than one unit in the last place in our tests). The
  `Float32` versions compute in `Float` and round once.
* `logaddexp`, `floorDivide` and `remainder` follow NumPy's C code (`npy_logaddexp`, `npy_divmod`)
  operation by operation.

Core compiles `Float.isNaN`, `Float.isInf` and `Float.isFinite` (and those of `Float32`) to calls to
functions of Lean's runtime, which the C compiler cannot inline. Their twins `isNaNImpl`, `isInfImpl`
and `isFiniteImpl` (`Numeric.Scalar.Float.Impl`) compute them with comparisons, `!(x == x)` for
`isNaN`, which the C compiler inlines into the loops of the elementwise functions; the `@[csimp]`
theorems
(`isNaN_eq_isNaNImpl`, …), proved from core's model of floats, substitute them in compiled code.
Core's definitions stay computable, so that the code compiled without these theorems (core's own)
keeps calling the runtime's functions, which compute the same: the linter
`linter.csimpNoncomputable` is off for these theorems.

In Lean's model of floating-point numbers there is a single NaN: `Float.toBits` and `Float.ofBits`
send every NaN to the same bits, with the sign bit clear. So `signbit` is false on every NaN, and
`copysign x y` is positive when `y` is NaN. NumPy keeps the sign bit of NaNs: there `signbit` of a
negative NaN is true.
-/

@[expose] public section

namespace Numeric

namespace Float

/-! ### Classification by comparisons -/

set_option linter.csimpNoncomputable false in
/-- The compiled `Float.isNaN` is a comparison. -/
@[csimp] theorem isNaN_eq_isNaNImpl : @_root_.Float.isNaN = @isNaNImpl := by
  funext x
  simp [isNaNImpl, _root_.Float.beq_self_eq_not_isNaN]

set_option linter.csimpNoncomputable false in
/-- The compiled `Float.isInf` is a comparison with the two infinities. -/
@[csimp] theorem isInf_eq_isInfImpl : @_root_.Float.isInf = @isInfImpl := by
  funext x
  show x.toModel.unpack.isInf =
    (x.toModel.unpack.beq _root_.Float.inf.toModel.unpack ||
      x.toModel.unpack.beq (-_root_.Float.inf).toModel.unpack)
  rw [_root_.Float.unpack_inf, _root_.Float.unpack_neg_inf]
  rcases x.toModel.unpack with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m, e, _⟩ <;> rfl

set_option linter.csimpNoncomputable false in
/-- The compiled `Float.isFinite` is a comparison with the two infinities. -/
@[csimp] theorem isFinite_eq_isFiniteImpl : @_root_.Float.isFinite = @isFiniteImpl := by
  funext x
  have h₁ : decide (-_root_.Float.inf < x) =
      (-_root_.Float.inf).toModel.unpack.lt x.toModel.unpack := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, _root_.Float.lt_iff_unpack_lt]
  have h₂ : decide (x < _root_.Float.inf) = x.toModel.unpack.lt _root_.Float.inf.toModel.unpack := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, _root_.Float.lt_iff_unpack_lt]
  show x.toModel.unpack.isFinite = _
  rw [isFiniteImpl, h₁, h₂, _root_.Float.unpack_inf, _root_.Float.unpack_neg_inf]
  rcases x.toModel.unpack with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m, e, _⟩ <;> rfl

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

/-- Rounds towards zero, as C's `trunc`. This is the specification; the code is `truncImpl`
(`trunc_eq_truncImpl`), which computes both roundings and selects one without a branch. -/
noncomputable def trunc (x : _root_.Float) : _root_.Float :=
  if x < 0 then x.ceil else x.floor

/-- The code of `trunc` computes `trunc`. -/
@[csimp] theorem trunc_eq_truncImpl : @trunc = @truncImpl := by
  funext x
  rfl

/-- Rounds to the nearest integer, half to even, as C's `rint` in the default rounding mode. This
is NumPy's `round` with `decimals = 0`; Lean core's `Float.round` rounds half away from zero.

Below `2 ^ 52`, adding `2 ^ 52` to `|x|` rounds it to an integer, half to even, and subtracting
`2 ^ 52` back is exact. -/
def rint (x : _root_.Float) : _root_.Float :=
  let a := x.abs
  if a < twoPow52 then copysign ((a + twoPow52) - twoPow52) x else x

/-- The integer significand and the exponent of a finite float: `|x| = m * 2 ^ e`. Inlined, so that
`fmod` allocates no pair. -/
@[inline] def decompose (x : _root_.Float) : Nat × Int :=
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

/-! ### Double-double arithmetic

A double-double is an unevaluated sum `hi + lo` of two floats with `|lo| ≤ ulp(hi) / 2`, which
carries about 106 bits. The error-free transformations below are classical (Knuth's two-sum,
Dekker's fast two-sum, and the exact product with fused multiply-add; see N. Higham, *Accuracy and
Stability of Numerical Algorithms*, and J.-M. Muller, *Elementary Functions*). -/

/-- The sum `s` of `a` and `b` rounded, and its error `e`: `a + b = s + e` exactly (Knuth's
two-sum, without assumption on the magnitudes). -/
@[inline] def twoSum (a b : _root_.Float) : _root_.Float × _root_.Float :=
  let s := a + b
  let bb := s - a
  (s, (a - (s - bb)) + (b - bb))

/-- The sum `s` of `a` and `b` rounded, and its error, for `|a| ≥ |b|` (Dekker's fast two-sum). -/
@[inline] def fastTwoSum (a b : _root_.Float) : _root_.Float × _root_.Float :=
  let s := a + b
  (s, b - (s - a))

/-- The product `p` of `a` and `b` rounded, and its error: `a b = p + e` exactly (with `fma`). -/
@[inline] def twoProd (a b : _root_.Float) : _root_.Float × _root_.Float :=
  let p := a * b
  (p, a.fma b (-p))

/-- The sum of two double-doubles, as a double-double. -/
@[inline] def ddAdd (a b : _root_.Float × _root_.Float) : _root_.Float × _root_.Float :=
  let (s, e) := twoSum a.1 b.1
  fastTwoSum s (e + (a.2 + b.2))

/-- The product of two double-doubles, as a double-double. -/
@[inline] def ddMul (a b : _root_.Float × _root_.Float) : _root_.Float × _root_.Float :=
  let (p, e) := twoProd a.1 b.1
  fastTwoSum p (e + (a.1 * b.2 + a.2 * b.1))

/-- `log 2` as a double-double, with a high part of 42 significant bits: `k * logTwoHi` is exact for
`|k| < 2 ^ 11`. -/
def logTwoHi : _root_.Float := .ofBits 0x3FE62E42FEFA3800

/-- The low part of `log 2` (`log 2 - logTwoHi`, rounded). -/
def logTwoLo : _root_.Float := .ofBits 0x3D2EF35793C76730

/-- `exp x - 1`, accurate also for `x` near `0`.

With `k` the integer nearest to `x / log 2` and `r = x - k log 2` (a double-double, `|r| ≤ 0.35`),
`expm1 r = r + r ^ 2 (1 / 2 + r (1 / 6 + r t))` is evaluated in double-double arithmetic, with the
tail `t = 1 / 24 + r / 120 + …` in `Float`; the result is `2 ^ k ((1 - 2 ^ -k) + expm1 r)` for
`k > 0` and `(2 ^ k - 1) + 2 ^ k expm1 r` for `k < 0`, summed in double-double and rounded once
(classical argument reduction, J.-M. Muller, *Elementary Functions*). The result is the correctly
rounded value except in rare hard cases; the C library's `expm1` is not correctly rounded, so the
two differ in the last bit for a few arguments in a hundred. -/
def expm1 (x : _root_.Float) : _root_.Float :=
  if x.isNaN then x
  else if 710 < x then _root_.Float.inf
  else if x < -40 then -1
  else if x.abs < .ofBits 0x3C90000000000000 then x
  else
    let kf := (x * .ofBits 0x3FF71547652B82FE).round
    let k : Int := kf.toInt64.toInt
    -- `r = x - k log 2`: `x - k logTwoHi` is exact.
    let rh := x - kf * logTwoHi
    let (pl, pe) := twoProd kf logTwoLo
    let r := ddAdd (rh, 0) (-pl, -pe)
    -- The tail `1 / 24 + r / 120 + r ^ 2 / 720 + …`, in `Float`.
    let z := r.1
    let t₃ : _root_.Float := 1 / 479001600 + z * (1 / 6227020800 + z * (1 / 87178291200))
    let t₂ : _root_.Float := 1 / 3628800 + z * (1 / 39916800 + z * t₃)
    let t₁ : _root_.Float := 1 / 40320 + z * (1 / 362880 + z * t₂)
    let t : _root_.Float := 1 / 24 + z * (1 / 120 + z * (1 / 720 + z * (1 / 5040 + z * t₁)))
    let sixth : _root_.Float × _root_.Float :=
      (.ofBits 0x3FC5555555555555, .ofBits 0x3C65555555555555)
    let a := ddAdd sixth (ddMul r (t, 0))
    let b := ddAdd (0.5, 0) (ddMul r a)
    let e := ddAdd r (ddMul (ddMul r r) b)
    if k == 0 then e.1 + e.2
    else if 0 < k then
      -- `2 ^ k (1 + e) - 1 = 2 ^ k ((1 - 2 ^ -k) + e)`.
      let c := ddAdd (twoSum 1 (-_root_.Float.scaleB 1 (-k))) e
      _root_.Float.scaleB (c.1 + c.2) k
    else
      let p := _root_.Float.scaleB 1 k
      let c := ddAdd (twoSum p (-1)) (p * e.1, p * e.2)
      c.1 + c.2

/-- `log (1 + x)`, accurate also for `x` near `0`.

`1 + x` is split exactly into `u + v` (two-sum) and written `2 ^ k (1 + f)` with
`√2 / 2 ≤ 1 + f < √2`, `f` a double-double; then `log (1 + f) = 2 atanh s` with `s = f / (2 + f)`,
`2 atanh s = 2 s + s R`, `R = 2 s ^ 2 / 3 + 2 s ^ 4 / 5 + …` (the first term in double-double, the
others in `Float`), and the result `k log 2 + log (1 + f)` is summed in double-double and rounded
once (J.-M. Muller, *Elementary Functions*). The result is the correctly rounded value except in
rare hard cases; the C library's `log1p` is not correctly rounded, so the two differ in the last bit
for a few arguments in a hundred. -/
def log1p (x : _root_.Float) : _root_.Float :=
  if x.isNaN then x
  else if x < -1 then x - x + (0 / 0 : _root_.Float)
  else if x == -1 then -_root_.Float.inf
  else if x.isInf then x
  else if x.abs < .ofBits 0x3E10000000000000 then x - x * x * 0.5
  else
    let (uh, ul) := twoSum 1 x
    let (m, e) := uh.frExp
    -- `m ∈ [1/2, 1)`; bring it to `[√2 / 2, √2)`.
    let low := m < .ofBits 0x3FE6A09E667F3BCD
    let m := if low then 2 * m else m
    let k : Int := if low then e - 1 else e
    -- `f = m - 1 + ul / 2 ^ k`, where `m - 1` is exact.
    let f := twoSum (m - 1) (_root_.Float.scaleB ul (-k))
    -- `s = f / (2 + f)` in double-double.
    let d := ddAdd (2, 0) f
    let sh := f.1 / d.1
    let rem := (f.1 - sh * d.1 - sh.fma d.1 (-(sh * d.1))) + f.2 - sh * d.2
    let s := fastTwoSum sh (rem / d.1)
    -- `R = 2 t / 3 + 2 t ^ 2 / 5 + …` with `t = s ^ 2`.
    let t := ddMul s s
    let w := t.1
    let tl₂ : _root_.Float := 2 / 17 + w * (2 / 19 + w * (2 / 21 + w * (2 / 23)))
    let tl₁ : _root_.Float := 2 / 9 + w * (2 / 11 + w * (2 / 13 + w * (2 / 15 + w * tl₂)))
    let tail := w * w * (2 / 5 + w * (2 / 7 + w * tl₁))
    let twoThirds : _root_.Float × _root_.Float :=
      (.ofBits 0x3FE5555555555555, .ofBits 0x3C85555555555555)
    let r := ddAdd (ddMul twoThirds t) (tail, 0)
    let l := ddAdd (2 * s.1, 2 * s.2) (ddMul s r)
    if k == 0 then l.1 + l.2
    else
      let kf := _root_.Float.ofInt k
      let (pl, pe) := twoProd kf logTwoLo
      let c := ddAdd (ddAdd (kf * logTwoHi, 0) (pl, pe)) l
      c.1 + c.2

/-- `sqrt (x ^ 2 + y ^ 2)` without undue overflow or underflow, as C's `hypot`: infinite if `x` or
`y` is infinite, even if the other one is NaN.

With `a ≥ b` the absolute values, the result is `a` when `b` is negligible (`b = 0` or
`a > 2 ^ 60 b`). Otherwise the parts are scaled by a power of two when `a > 2 ^ 500` or
`b < 2 ^ -500`, and `h = sqrt (a ^ 2 + b ^ 2)` gets one correction step
`h - (h ^ 2 - a ^ 2 - b ^ 2) / (2 h)`, whose residual is computed without fused multiply-add as in
C. F. Borges, *An improved algorithm for hypot(a, b)* (ACM TOMS 47(1), 2021; arXiv 1904.09481):
with `d = h - b` when `h ≤ 2 b`, and
`d = h - a` otherwise, the residual is `a (2 d - a) + (d - 2 (a - b)) d`, respectively
`2 d (a - 2 b) + ((4 d - b) b + d ^ 2)`.

Tuned against NumPy's outputs (which are the C library's): the grouping of the last two terms of
the second residual, and the thresholds, are those that reproduce them; on 40 million arguments,
including subnormal and huge ones, the results agree bit for bit. -/
def hypot (x y : _root_.Float) : _root_.Float :=
  let a := x.abs
  let b := y.abs
  if a.isInf || b.isInf then _root_.Float.inf
  else if a.isNaN || b.isNaN then a + b
  else
    let (a, b) := if a < b then (b, a) else (a, b)
    -- Now `b ≤ a`. If `b / a < 2 ^ -60`, the result rounds to `a`.
    if b == 0 || .ofBits 0x43B0000000000000 * b < a then a + b
    else
      -- Scale by `2 ^ -600` if `a > 2 ^ 500`, by `2 ^ 600` if `b < 2 ^ -500`.
      let s : _root_.Float :=
        if .ofBits 0x5F30000000000000 < a then .ofBits 0x1A70000000000000
        else if b < .ofBits 0x20B0000000000000 then .ofBits 0x6570000000000000
        else 1
      let a := a * s
      let b := b * s
      let h := (a * a + b * b).sqrt
      -- The residual `h ^ 2 - a ^ 2 - b ^ 2`.
      let r :=
        if h ≤ 2 * b then
          let d := h - b
          a * (2 * d - a) + (d - 2 * (a - b)) * d
        else
          let d := h - a
          2 * d * (a - 2 * b) + ((4 * d - b) * b + d * d)
      (h - r / (2 * h)) / s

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

/-- NumPy's `floor_divide` on floats: the floor of `a / b`, as `npy_floor_divide`. This is the
specification; the code is `floorDivideImpl` (`floorDivide_eq_floorDivideImpl`, in
`Numeric.Scalar.Ops`), which computes the quotient alone, without allocating pairs. -/
noncomputable def floorDivide (a b : _root_.Float) : _root_.Float := (divmod a b).1

/-- NumPy's `remainder` on floats: `a - floorDivide a b * b`, with the sign of `b`, as
`npy_remainder`. This is the specification; the code is `remainderImpl`
(`remainder_eq_remainderImpl`, in `Numeric.Scalar.Ops`), which computes the remainder alone. -/
noncomputable def remainder (a b : _root_.Float) : _root_.Float := (divmod a b).2

end Float

namespace Float32

/-! ### Classification by comparisons -/

set_option linter.csimpNoncomputable false in
/-- The compiled `Float32.isNaN` is a comparison. -/
@[csimp] theorem isNaN_eq_isNaNImpl : @_root_.Float32.isNaN = @isNaNImpl := by
  funext x
  simp [isNaNImpl, _root_.Float32.beq_self_eq_not_isNaN]

set_option linter.csimpNoncomputable false in
/-- The compiled `Float32.isInf` is a comparison with the two infinities. -/
@[csimp] theorem isInf_eq_isInfImpl : @_root_.Float32.isInf = @isInfImpl := by
  funext x
  show x.toModel.unpack.isInf =
    (x.toModel.unpack.beq _root_.Float32.inf.toModel.unpack ||
      x.toModel.unpack.beq (-_root_.Float32.inf).toModel.unpack)
  rw [_root_.Float32.unpack_inf, _root_.Float32.unpack_neg_inf]
  rcases x.toModel.unpack with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m, e, _⟩ <;> rfl

set_option linter.csimpNoncomputable false in
/-- The compiled `Float32.isFinite` is a comparison with the two infinities. -/
@[csimp] theorem isFinite_eq_isFiniteImpl : @_root_.Float32.isFinite = @isFiniteImpl := by
  funext x
  have h₁ : decide (-_root_.Float32.inf < x) =
      (-_root_.Float32.inf).toModel.unpack.lt x.toModel.unpack := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, _root_.Float32.lt_iff_unpack_lt]
  have h₂ : decide (x < _root_.Float32.inf) =
      x.toModel.unpack.lt _root_.Float32.inf.toModel.unpack := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, _root_.Float32.lt_iff_unpack_lt]
  show x.toModel.unpack.isFinite = _
  rw [isFiniteImpl, h₁, h₂, _root_.Float32.unpack_inf, _root_.Float32.unpack_neg_inf]
  rcases x.toModel.unpack with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m, e, _⟩ <;> rfl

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

/-- Rounds towards zero, as C's `truncf`. This is the specification; the code is `truncImpl`
(`trunc_eq_truncImpl`). -/
noncomputable def trunc (x : _root_.Float32) : _root_.Float32 :=
  if x < 0 then x.ceil else x.floor

/-- The code of `trunc` computes `trunc`. -/
@[csimp] theorem trunc_eq_truncImpl : @trunc = @truncImpl := by
  funext x
  rfl

/-- Rounds to the nearest integer, half to even, as C's `rintf`. -/
def rint (x : _root_.Float32) : _root_.Float32 :=
  let a := x.abs
  if a < twoPow23 then copysign ((a + twoPow23) - twoPow23) x else x

/-- C's `fmodf`, computed exactly in `Float`: the remainder of two `Float32`s is a `Float32`. -/
def fmod (x y : _root_.Float32) : _root_.Float32 :=
  (Float.fmod x.toFloat y.toFloat).toFloat32

/-- `exp x - 1`, computed in `Float` and rounded: the correctly rounded result except in rare
double roundings. It differs from the C library's `expm1f`, which is not correctly rounded, in the
last bit for a few arguments in a hundred. -/
def expm1 (x : _root_.Float32) : _root_.Float32 := (Float.expm1 x.toFloat).toFloat32

/-- `log (1 + x)`, computed in `Float` and rounded: the correctly rounded result except in rare
double roundings. It differs from the C library's `log1pf` in the last bit for a few arguments in a
hundred. -/
def log1p (x : _root_.Float32) : _root_.Float32 := (Float.log1p x.toFloat).toFloat32

/-- `sqrt (x ^ 2 + y ^ 2)`, computed in `Float`, where the squares are exact, and rounded once:
infinite if `x` or `y` is infinite. This is the C library's `hypotf` bit for bit (tuned against
NumPy's outputs, on 40 million arguments). -/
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

/-- NumPy's `floor_divide` on `Float32`. This is the specification; the code is
`floorDivideImpl` (`floorDivide_eq_floorDivideImpl`, in `Numeric.Scalar.Ops`). -/
noncomputable def floorDivide (a b : _root_.Float32) : _root_.Float32 := (divmod a b).1

/-- NumPy's `remainder` on `Float32`. This is the specification; the code is `remainderImpl`
(`remainder_eq_remainderImpl`, in `Numeric.Scalar.Ops`). -/
noncomputable def remainder (a b : _root_.Float32) : _root_.Float32 := (divmod a b).2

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
