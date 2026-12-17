/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne

The functions `Complex.reciprocal`, `Complex.sign`, `Complex.expm1`, `Complex.log1p`,
`Complex.log2`, `Complex.log10`, `Complex.rint`, `Complex.isNaN`, `Complex.isInf`,
`Complex.isFinite`, `Complex.maximum`, `Complex.minimum`, `Complex.lt`, `Complex.le` and the integer
powers of `Complex.pow` of this file are translated to Lean from NumPy 2.5.5 and modified. The
original code is in `numpy/_core/src/umath/funcs.inc.src`, `numpy/_core/src/umath/loops.c.src` and
`numpy/_core/src/npymath/npy_math_complex.c.src` (the integer exponents of `npy_cpow` only), which
this notice covers:
Copyright (c) 2005-2025, NumPy Developers. All rights reserved.
It is released under the BSD 3-Clause license, reproduced in the file LICENSES/NumPy.txt.
-/
module

public import Numeric.Complex
public import Numeric.Scalar.Ops

/-!
# Elementwise functions of complex numbers

The elementwise functions of NumPy on complex numbers (`Complex64` and `Complex128`), on top of the
arithmetic of `Numeric.Complex`: `Complex.exp`, `log`, `sqrt`, the trigonometric and hyperbolic
functions and their inverses, `expm1`, `log1p`, `log2`, `log10`, `pow`, `sign`, `reciprocal`,
`rint`, `isNaN`, `isInf`, `isFinite`, `maximum`, `minimum`, and NumPy's lexicographic order (`<` and
`≤` on `Complex α`).

## How NumPy computes them

On Linux, NumPy computes `exp`, `log`, `sqrt`, the trigonometric and hyperbolic functions and their
inverses with the C library's complex functions (`cexp`, `clog`, `csqrt`, …, `catanh`), and the
other functions with its own formulas. The C library follows Annex G of the C standard (ISO/IEC
9899) for special values (infinities, NaNs, signed zeros) and branch cuts.

The functions of this file are written from the following sources only, and then tuned by
comparing their outputs with NumPy's (black-box testing, on millions of arguments, special values,
huge, tiny and subnormal parts included):

* Annex G of the C standard, for the special values, the branch cuts and the identities
  `csin z = -i csinh (i z)`, `ccos z = ccosh (i z)`, `ctan z = -i ctanh (i z)`,
  `casin z = -i casinh (i z)`, `cacos z = ± i cacosh z`;
* the textbook formulas `exp (x + i y) = exp x (cos y + i sin y)`, `log z = log |z| + i arg z`,
  `sinh (x + i y) = sinh x cos y + i cosh x sin y`,
  `tanh (x + i y) = (sinh x cosh x + i sin y cos y) / (sinh x ^ 2 + cos y ^ 2)`,
  `asinh z = log (z + sqrt (z ^ 2 + 1))`, `acosh z = log (z + sqrt (z ^ 2 - 1))`;
* W. Kahan, *Branch Cuts for Complex Elementary Functions* (1987), for `csqrt`
  (`sqrt ((|x| + |z|) / 2)` and the scalings), for `catanh`
  (`log1p (4 x / ((1 - x) ^ 2 + y ^ 2)) / 4` and `atan2 (2 y, (1 - x) (1 + x) - y ^ 2) / 2`), and
  for `log |z|` near the unit circle (`log1p ((x - 1) (x + 1) + y ^ 2) / 2`);
* T. E. Hull, T. F. Fairgrieve, P. T. P. Tang, *Implementing the complex arcsine and arc-cosine
  functions using exception handling* (ACM TOMS 23(3), 1997), for `casin` and `cacos` near the
  branch points `± 1` (`ComplexKernel.hullAsinAcos`);
* NumPy's own code, for `expm1`, `log1p`, `log2`, `log10`, `sign`, `reciprocal`, `rint`, `maximum`,
  `minimum`, the order, and the integer exponents of `pow`.

The thresholds and the order of the operations, where the sources leave them open, are those that
reproduce NumPy's outputs. The docstring of each function says how close it gets.

## Accuracy against NumPy

The algorithms reproduce the C library's operation by operation, but some of the real functions they
call are not the same, and one region is computed with another algorithm:

* `Float.log1p` and `Float.expm1` (and their `Float32` versions) are computed in Lean, correctly
  rounded; the C library's `log1p` and `expm1` are not, and differ from them in the last bit for a
  few arguments in a hundred. `log`, `log2`, `log10`, `atanh`, `atan`, `asin`, `acos`, `asinh`,
  `acosh` and `pow` call `log1p`, and `expm1` calls `expm1`.
* On `complex128`, the C library computes `cos y` and `sin y` with `sincos`, which on CPUs with
  fused multiply-add is not the code of `sin` and `cos`: about one argument in a thousand gets a
  sine or cosine one unit in the last place (ULP) apart from Lean's `Float.sin` and `Float.cos`
  (which call the C library's `sin` and `cos`). Lean core has no `sincos`, so `exp`, `sin`, `cos`,
  `tan`, `sinh`, `cosh`, `tanh` and `pow` on `complex128` can differ from NumPy's for these
  arguments.
* On `complex128`, the C library computes `x ^ 2 + y ^ 2 - 1` (in `log`, `atanh`, `atan` near the
  unit circle) with an error of up to about a quarter of an ULP before rounding; this file rounds it
  correctly (`ComplexFloat.x2y2m1`).
* `asin`, `acos`, `asinh`, `acosh` use the algorithm of Hull et al. near their branch points
  (`|re z| < 3 / 2` and `|im z| < 1 / 2` for `acosh`, …), not the C library's.

So, compared with NumPy on samples of millions of arguments (special values, huge, tiny and
subnormal parts included):

* bit for bit: `isNaN`, `isInf`, `isFinite`, `rint`, `reciprocal`, `sign`, `maximum`, `minimum`, the
  order, `sqrt`, `log1p`, and on `complex64` also `exp`, `sin`, `cos`, `tan`, `sinh`, `cosh`,
  `tanh`;
* within a few ULPs, NaNs and infinities at the same places: the others. The largest differences
  observed are 2 ULPs for `exp`, `sin`, `cos`, `sinh`, `cosh` on `complex128` (4 for `tan`, `tanh`
  in a part much smaller than the other), 1 ULP for `atanh` and `atan`, 2 for `log`, 3 for `log2`
  and `log10`, 4 for `asin`, `acos`, `asinh`, `acosh`; for `expm1`, whose real part cancels, 2 ULPs
  of the larger part.
-/

@[expose] public section

namespace Numeric

/-- The operations on floating-point numbers from which the complex functions are built, with
instances for `Float` and `Float32`: the arithmetic and comparisons, the C library's real functions
(as Lean core and `Numeric.Scalar.Float` provide them), and the constants of the format. -/
class ComplexFloat (α : Type) extends ComplexPart α, Add α, Sub α, Mul α, Div α, Neg α, LT α, LE α,
    BEq α, Zero α, One α where
  /-- `<` is decidable. -/
  decLt : DecidableLT α
  /-- `≤` is decidable. -/
  decLe : DecidableLE α
  /-- The number nearest to a `Float`: the constants of the algorithms. -/
  ofFloat : Float → α
  /-- The value as a `Float` (exact). -/
  toFloat : α → Float
  /-- The exponential. -/
  exp : α → α
  /-- `exp x - 1`. -/
  expm1 : α → α
  /-- The natural logarithm. -/
  log : α → α
  /-- `log (1 + x)`. -/
  log1p : α → α
  /-- The sine. -/
  sin : α → α
  /-- The cosine. -/
  cos : α → α
  /-- The hyperbolic sine. -/
  sinh : α → α
  /-- The hyperbolic cosine. -/
  cosh : α → α
  /-- The inverse sine. -/
  asin : α → α
  /-- The inverse cosine. -/
  acos : α → α
  /-- The inverse tangent. -/
  atan : α → α
  /-- `atan2 y x`: the angle of the point `(x, y)`. -/
  atan2 : α → α → α
  /-- `sqrt (x ^ 2 + y ^ 2)`. -/
  hypot : α → α → α
  /-- `x` with the sign of `y`. -/
  copysign : α → α → α
  /-- Rounding to the nearest integer, half to even. -/
  rint : α → α
  /-- Whether the number is infinite. -/
  isInf : α → Bool
  /-- Whether the number is finite. -/
  isFinite : α → Bool
  /-- Whether the sign bit is set (false on NaN). -/
  signbit : α → Bool
  /-- `x * 2 ^ n`, rounded once. -/
  scaleB : α → Int → α
  /-- `x ^ 2 + y ^ 2 - 1`, rounded once (up to rare double roundings). -/
  x2y2m1 : α → α → α
  /-- The distance from `1` to the next number: `2 ^ -52` or `2 ^ -23`. -/
  epsilon : α
  /-- The smallest positive normal number. -/
  minNormal : α
  /-- The largest finite number. -/
  maxFinite : α
  /-- The number of bits of the significand: `53` or `24`. -/
  mantDig : Int
  /-- `709` or `88`: the C library's complex exponential computes `exp (x - t)` above this. -/
  expCut : α
  /-- `354` or `44`: the C library's complex hyperbolic tangent switches to its asymptotic form
  above this. -/
  tanhCut : α

attribute [instance_reducible, instance] ComplexFloat.decLt ComplexFloat.decLe

namespace Float

/-- `x ^ 2 + y ^ 2 - 1`, computed with error-free transformations (the squares split into a rounded
part and an exact error with `fma`, two two-sums) and rounded once at the end, up to rare double
roundings. -/
def x2y2m1 (x y : _root_.Float) : _root_.Float :=
  let xh := x * x
  let xl := x.fma x (-xh)
  let yh := y * y
  let yl := y.fma y (-yh)
  let s₁e₁ := twoSum xh (-1)
  let s₂e₂ := twoSum s₁e₁.1 yh
  s₂e₂.1 + (((s₂e₂.2 + s₁e₁.2) + xl) + yl)

end Float

namespace Float32

/-- `x ^ 2 + y ^ 2 - 1`, computed as `(x ^ 2 - 1) + y ^ 2` in `Float`, where `x ^ 2 - 1` is exact,
and rounded to `Float32`. This is the order that reproduces NumPy's (the C library's) results. -/
def x2y2m1 (x y : _root_.Float32) : _root_.Float32 :=
  let a := x.toFloat
  let b := y.toFloat
  ((a * a - 1) + b * b).toFloat32

end Float32

instance : ComplexFloat Float where
  decLt := inferInstance
  decLe := inferInstance
  ofFloat x := x
  toFloat x := x
  exp := Float.exp
  expm1 := Float.expm1
  log := Float.log
  log1p := Float.log1p
  sin := Float.sin
  cos := Float.cos
  sinh := Float.sinh
  cosh := Float.cosh
  asin := Float.asin
  acos := Float.acos
  atan := Float.atan
  atan2 := Float.atan2
  hypot := Float.hypot
  copysign := Float.copysign
  rint := Float.rint
  isInf := Float.isInf
  isFinite := Float.isFinite
  signbit := Float.signbit
  scaleB := Float.scaleB
  x2y2m1 := Float.x2y2m1
  epsilon := .ofBits 0x3CB0000000000000
  minNormal := .ofBits 0x0010000000000000
  maxFinite := .ofBits 0x7FEFFFFFFFFFFFFF
  mantDig := 53
  expCut := 709
  tanhCut := 354

instance : ComplexFloat Float32 where
  decLt := inferInstance
  decLe := inferInstance
  ofFloat x := x.toFloat32
  toFloat x := x.toFloat
  exp := Float32.exp
  expm1 := Float32.expm1
  log := Float32.log
  log1p := Float32.log1p
  sin := Float32.sin
  cos := Float32.cos
  sinh := Float32.sinh
  cosh := Float32.cosh
  asin := Float32.asin
  acos := Float32.acos
  atan := Float32.atan
  atan2 := Float32.atan2
  hypot := Float32.hypot
  copysign := Float32.copysign
  rint := Float32.rint
  isInf := Float32.isInf
  isFinite := Float32.isFinite
  signbit := Float32.signbit
  scaleB := Float32.scaleB
  x2y2m1 := Float32.x2y2m1
  epsilon := .ofBits 0x34000000
  minNormal := .ofBits 0x00800000
  maxFinite := .ofBits 0x7F7FFFFF
  mantDig := 24
  expCut := 88
  tanhCut := 44

/-! ### The complex functions on the parts

The functions of this namespace take the real and imaginary parts and return a complex number; the
functions of `Numeric.Complex` apply them. They are named after the C library's functions. -/

namespace ComplexKernel

open ComplexFloat

variable {α : Type} [ComplexFloat α]

/-- The number nearest to the `Float` `x`. -/
@[inline] def k (x : Float) : α := ofFloat x

/-- Whether `x` is NaN. -/
@[inline] def isNan (x : α) : Bool := ComplexPart.isNaN x

/-- `|x|`. -/
@[inline] def fabs (x : α) : α := ComplexPart.abs x

/-- The square root. -/
@[inline] def rsqrt (x : α) : α := ComplexPart.sqrt x

/-- Positive infinity. -/
@[inline] def infty : α := ComplexPart.inf

/-- NaN. -/
@[inline] def nanv : α := infty - infty

/-- `π / 2`. -/
@[inline] def piHalf : α := k (.ofBits 0x3FF921FB54442D18)

/-- `π / 4`. -/
@[inline] def piQuarter : α := k (.ofBits 0x3FE921FB54442D18)

/-- `π`. -/
@[inline] def piv : α := k (.ofBits 0x400921FB54442D18)

/-- `log 2`. -/
@[inline] def ln2 : α := k (.ofBits 0x3FE62E42FEFA39EF)

/-- The larger of two numbers that are not NaN. -/
@[inline] def fmax (a b : α) : α := if a < b then b else a

/-- The smaller of two numbers that are not NaN. -/
@[inline] def fmin (a b : α) : α := if a < b then a else b

/-- `sin y` and `cos y`, or `(s0, 1)` when `y = 0`. -/
@[inline] def sinCos (y s0 : α) : α × α := if y == 0 then (s0, 1) else (sin y, cos y)

/-- The complex exponential, as the C library's `cexp`: `exp x (cos y + i sin y)`. For `x > t`
(`t = 709`, or `88` for `Float32`), `exp x` would overflow while the result may not: `sin y` and
`cos y` are first multiplied by `exp t`, once or twice, and `x` reduced accordingly. Special values
as in Annex G (G.6.3.1), with the signs of the unspecified zeros and infinities of the C library. -/
def cexp (x y : α) : Complex α :=
  if isFinite x then
    if isFinite y then
      let sc := sinCos y 0
      let t : α := expCut
      let et := exp t
      let x₁ := if t < x then x - t else x
      let s₁ := if t < x then sc.1 * et else sc.1
      let c₁ := if t < x then sc.2 * et else sc.2
      let x₂ := if t < x₁ && t < x then x₁ - t else x₁
      let s₂ := if t < x₁ && t < x then s₁ * et else s₁
      let c₂ := if t < x₁ && t < x then c₁ * et else c₁
      let e := exp x₂
      ⟨e * c₂, if y == 0 then y else e * s₂⟩
    else ⟨nanv, nanv⟩
  else if isInf x then
    if isFinite y then
      let v : α := if 0 < x then infty else 0
      if y == 0 then ⟨v, y⟩
      else ⟨copysign v (cos y), copysign v (sin y)⟩
    else if 0 < x then ⟨infty, nanv⟩
    else ⟨0, copysign 0 y⟩
  else if y == 0 then ⟨nanv, y⟩
  else ⟨nanv, nanv⟩

/-- `exp |x| / 2` times `sin y` and `cos y` for `|x| > t`, without undue overflow, as the C
library's `csinh` and `ccosh`: the factors are multiplied by `exp t / 2`, then by `exp t` if
`|x| - t > t`, then by `exp` of the rest. Returns `(e s, e c)`. -/
def bigScale (ax s c : α) : α × α :=
  let t : α := expCut
  let et := exp t
  let h := et / k 2
  let rx := ax - t
  let s := s * h
  let c := c * h
  let s := if t < rx then s * et else s
  let c := if t < rx then c * et else c
  let rx := if t < rx then rx - t else rx
  let e := exp rx
  (e * s, e * c)

/-- The complex hyperbolic sine, as the C library's `csinh`: `sinh x cos y + i cosh x sin y`. For
`|x| > t`, `sinh x` and `cosh x` are `± exp |x| / 2`, computed as for `cexp` (`bigScale`). Special
values as in Annex G (G.6.2.5). -/
def csinh (x y : α) : Complex α :=
  if isFinite x && isFinite y then
    let sc := sinCos y 0
    let t : α := expCut
    let ax := fabs x
    if t < ax then
      let c := if x < 0 then -sc.2 else sc.2
      let r := bigScale ax sc.1 c
      ⟨r.2, if y == 0 then y else r.1⟩
    else ⟨sinh x * sc.2, if y == 0 then y else cosh x * sc.1⟩
  else if isFinite x then
    if x == 0 then ⟨x, nanv⟩ else ⟨nanv, nanv⟩
  else if isInf x then
    if y == 0 then ⟨x, y⟩
    else if isFinite y then ⟨copysign infty x * cos y, infty * sin y⟩
    else ⟨infty, nanv⟩
  else if y == 0 then ⟨nanv, y⟩
  else ⟨nanv, nanv⟩

/-- The complex hyperbolic cosine, as the C library's `ccosh`: `cosh x cos y + i sinh x sin y`,
computed as `csinh` for large `|x|`. Special values as in Annex G (G.6.2.4). -/
def ccosh (x y : α) : Complex α :=
  if isFinite x && isFinite y then
    let sc := sinCos y y
    let t : α := expCut
    let ax := fabs x
    if t < ax then
      let s := if x < 0 then -sc.1 else sc.1
      let r := bigScale ax s sc.2
      ⟨r.2, if y == 0 then (if x < 0 then -y else y) else r.1⟩
    else ⟨cosh x * sc.2, sinh x * sc.1⟩
  else if isFinite x then
    if x == 0 then ⟨nanv, 0⟩ else ⟨nanv, nanv⟩
  else if isInf x then
    if y == 0 then ⟨infty, copysign 1 x * y⟩
    else if isFinite y then ⟨infty * cos y, copysign infty x * sin y⟩
    else ⟨infty, nanv⟩
  else if y == 0 then ⟨nanv, y⟩
  else ⟨nanv, nanv⟩

/-- The complex hyperbolic tangent, as the C library's `ctanh`:
`(sinh x cosh x + i sin y cos y) / (sinh x ^ 2 + cos y ^ 2)`. For `|x| > t` (`t = 354`, or `44`),
the real part is `± 1` and the imaginary part `4 sin y cos y / exp (2 |x|)`, divided by `exp (2 t)`
first. Special values as in Annex G (G.6.2.6). -/
def ctanh (x y : α) : Complex α :=
  if isFinite x && isFinite y then
    let sc := sinCos y y
    let t : α := tanhCut
    if t < fabs x then
      let e2t := exp (k 2 * t)
      let rx := fabs x - t
      let im := k 4 * sc.1 * sc.2 / e2t
      let im := if t < rx then im / e2t else im / exp (k 2 * rx)
      ⟨copysign 1 x, im⟩
    else
      let sh := sinh x
      let ch := cosh x
      let d := sh * sh + sc.2 * sc.2
      ⟨sh * ch / d, sc.1 * sc.2 / d⟩
  else if isInf x then
    let im : α :=
      if isFinite y then
        let sc := sinCos y y
        copysign 0 (sc.1 * sc.2)
      else copysign 0 y
    ⟨copysign 1 x, im⟩
  else if x == 0 then ⟨x, nanv⟩
  else if isNan x && y == 0 then ⟨nanv, y⟩
  else ⟨nanv, nanv⟩

/-- The scaling of `csqrt`: the scale `k` and the scaled parts. Huge arguments are scaled by `1 / 4`
(`k = 1`; a part too small to scale is replaced by a zero of its sign), tiny ones by `4 ^ -k` with
`k = -⌊(p + 1) / 2⌋` (`p` the number of bits of the significand). -/
def csqrtScale (x y : α) : Int × α × α :=
  let big : α := maxFinite / k 4
  let small : α := k 4 * minNormal
  if big < fabs x then
    (1, scaleB x (-2), if small ≤ fabs y then scaleB y (-2) else copysign 0 y)
  else if big < fabs y then
    (1, if small ≤ fabs x then scaleB x (-2) else copysign 0 x, scaleB y (-2))
  else if fabs x < k 2 * minNormal && fabs y < k 2 * minNormal then
    let sc := -((mantDig (α := α) + 1) / 2)
    (sc, scaleB x (-2 * sc), scaleB y (-2 * sc))
  else (0, x, y)

/-- The complex square root, as the C library's `csqrt`, by Kahan's algorithm: with
`t = sqrt ((|x| + |z|) / 2)`, the result is `t + i y / (2 t)` for `x > 0`, and
`|y| / (2 t) + i t` (sign of `y`) otherwise, after the scaling of `csqrtScale`. When the argument
was scaled down, the smaller part is computed from the unscaled `y` and the scaled-back larger part.
Special values as in Annex G (G.6.4.2). -/
def csqrt (x y : α) : Complex α :=
  if isInf y then ⟨infty, y⟩
  else if isInf x then
    if 0 < x then ⟨x, if isNan y then y else copysign 0 y⟩
    else ⟨if isNan y then y else 0, copysign infty y⟩
  else if isNan x || isNan y then ⟨nanv, nanv⟩
  else if y == 0 then
    if x < 0 then ⟨0, copysign (rsqrt (-x)) y⟩
    else ⟨fabs (rsqrt x), copysign 0 y⟩
  else if x == 0 then
    let ay := fabs y
    let r := if k 2 * minNormal ≤ ay then rsqrt (k 0.5 * ay) else k 0.5 * rsqrt (k 2 * ay)
    ⟨r, copysign r y⟩
  else
    let p := csqrtScale x y
    let scale := p.1
    let xs := p.2.1
    let ys := p.2.2
    let d := hypot xs ys
    let rs : α × α :=
      if 0 < xs then
        let r := rsqrt (k 0.5 * (d + xs))
        if scale == 1 then
          let r := scaleB r 1
          (r, y / (k 2 * r))
        else
          let s := k 0.5 * (ys / r)
          if scale == 0 then (r, s) else (scaleB r scale, scaleB s scale)
      else
        let s := rsqrt (k 0.5 * (d - xs))
        if scale == 1 then
          let s := scaleB s 1
          (fabs (y / (k 2 * s)), s)
        else
          let r := fabs (k 0.5 * (ys / s))
          if scale == 0 then (r, s) else (scaleB r scale, scaleB s scale)
    ⟨rs.1, copysign rs.2 y⟩

/-- The real part of the complex logarithm, as the C library's `clog`, for `a ≥ b ≥ 0` the absolute
values of the parts, not both zero. After scaling by `1 / 2` if `a` is above half the largest
number, and by `2 ^ p` (`p` the number of bits of the significand) if `a` is subnormal:

* if `a = 1`, or `1 < a < 2` and `b < 1`, or `1 / 2 ≤ a < 1` and `b < ε / 2`, the result is
  `log1p ((a - 1) (a + 1) + b ^ 2) / 2` (Kahan);
* if `a < 1` and `a ^ 2 + b ^ 2 ≥ 1 / 2`, it is `log1p (a ^ 2 + b ^ 2 - 1) / 2`, with
  `a ^ 2 + b ^ 2 - 1` from `ComplexFloat.x2y2m1`;
* otherwise it is `log (hypot a b)`, minus the scaling times `log 2`. -/
def logAbs (a b : α) : α :=
  let scale : Int :=
    if maxFinite / k 2 < a then -1 else if a < minNormal then mantDig (α := α) else 0
  let a := if scale == 0 then a else scaleB a scale
  let b := if scale == 0 then b else scaleB b scale
  if scale == 0 && (a == 1 || (decide (1 < a) && decide (a < k 2) && decide (b < 1)) ||
      (decide (a < 1) && decide (k 0.5 ≤ a) && decide (b < epsilon / k 2))) then
    log1p ((a - 1) * (a + 1) + b * b) / k 2
  else if scale == 0 && decide (a < 1) && decide (b < 1) && decide (k 0.5 ≤ a * a + b * b) then
    log1p (x2y2m1 a b) / k 2
  else log (hypot a b) - k (Float.ofInt scale) * ln2

/-- The complex logarithm, as the C library's `clog`: `logAbs |x| |y| + i atan2 y x` (the larger
absolute value first). Special values as in Annex G (G.6.3.2). -/
def clog (x y : α) : Complex α :=
  let im := atan2 y x
  if isNan x || isNan y then
    if isInf x || isInf y then ⟨infty, nanv⟩ else ⟨nanv, nanv⟩
  else if isInf x || isInf y then ⟨infty, im⟩
  else
    let ax := fabs x
    let ay := fabs y
    if ax == 0 && ay == 0 then ⟨-1 / ax, im⟩
    else ⟨logAbs (fmax ax ay) (fmin ax ay), im⟩

/-- `atan2 (2 y, D) / 2` with `D = 1 - x ^ 2 - y ^ 2`, as the C library's `catanh` computes it:
`(1 - x) (1 + x) - y ^ 2` (or with `x` and `y` swapped, when `|x| < |y|`), without the smaller
square when it is below `ε / 2`, and as `-x2y2m1` when the larger absolute value `a` is below `1`
and `a ≥ 3 / 4` or the smaller one is at least `1 / 2`. -/
def atanhIm (x y : α) : α :=
  let ax := fabs x
  let ay := fabs y
  let a := fmax ax ay
  let b := fmin ax ay
  let d :=
    if b < epsilon / k 2 then
      if ax < ay then (1 - y) * (1 + y) else (1 - x) * (1 + x)
    else if decide (a < 1) && (decide (k 0.75 ≤ a) || decide (k 0.5 ≤ b)) then -x2y2m1 a b
    else if ax < ay then (1 - y) * (1 + y) - x * x
    else (1 - x) * (1 + x) - y * y
  atan2 (k 2 * y) d / k 2

/-- `Re (atanh (x + i y))` for finite arguments below `16 / ε`, as the C library's `catanh`:
`log1p (4 x / d) / 4` with `d = (1 - x) ^ 2 + y ^ 2`, or `log (n / d) / 4` with
`n = (1 + x) ^ 2 + y ^ 2` when `n < d / 2`; `(log 2 - log |y|) / 2` (sign of `x`) for `|x| = 1` and
`|y| < ε ^ 2` (Kahan's formulas). -/
def atanhRe (x y : α) : α :=
  let eps : α := epsilon
  if fabs x == 1 && fabs y < eps * eps then copysign ((ln2 - log (fabs y)) / k 2) x
  else
    let num := (1 + x) * (1 + x) + y * y
    let den := (1 - x) * (1 - x) + y * y
    if num < k 0.5 * den then log (num / den) / k 4 else log1p (k 4 * x / den) / k 4

/-- `1 / (x + i y)` for `|x|` or `|y|` above `16 / ε`, as the C library's `catanh` computes the
real part there: `x / y / y` if `|x| ≤ 1`, `1 / x` if `|y| ≤ 1`, otherwise `x / h / h / 4` with
`h = hypot (x / 2) (y / 2)`. -/
def bigRecipRe (x y : α) : α :=
  if fabs x ≤ 1 then x / y / y
  else if fabs y ≤ 1 then 1 / x
  else
    let h := hypot (x / k 2) (y / k 2)
    x / h / h / k 4

/-- The complex inverse hyperbolic tangent, as the C library's `catanh`, with Kahan's formulas
(`atanhRe`, `atanhIm`); for `|x|` or `|y|` above `16 / ε` the result is `bigRecipRe` plus
`± i π / 2`. Special values as in Annex G (G.6.2.3). -/
def catanh (x y : α) : Complex α :=
  if isNan x || isNan y then
    if isInf y then ⟨copysign 0 x, copysign piHalf y⟩
    else if isInf x then ⟨copysign 0 x, nanv⟩
    else if x == 0 then ⟨x, nanv⟩
    else ⟨nanv, nanv⟩
  else if isInf x || isInf y then ⟨copysign 0 x, copysign piHalf y⟩
  else if x == 0 && y == 0 then ⟨x, y⟩
  else
    let eps : α := epsilon
    if k 16 / eps ≤ fabs x || k 16 / eps ≤ fabs y then ⟨bigRecipRe x y, copysign piHalf y⟩
    else ⟨atanhRe x y, atanhIm x y⟩

/-- The complex inverse tangent, as the C library's `catan`: `catanh` with the roles of the real and
imaginary parts exchanged (the C library writes it separately, so that `catan z` is not
`-i catanh (i z)` bit for bit). Special values as in Annex G, through `catan z = -i catanh (i z)`.
-/
def catan (x y : α) : Complex α :=
  if isNan x || isNan y then
    if isInf x then ⟨copysign piHalf x, copysign 0 y⟩
    else if isInf y then ⟨nanv, copysign 0 y⟩
    else if y == 0 then ⟨nanv, y⟩
    else ⟨nanv, nanv⟩
  else if isInf x || isInf y then ⟨copysign piHalf x, copysign 0 y⟩
  else if x == 0 && y == 0 then ⟨x, y⟩
  else
    let eps : α := epsilon
    if k 16 / eps ≤ fabs x || k 16 / eps ≤ fabs y then ⟨copysign piHalf x, bigRecipRe y x⟩
    else ⟨atanhIm y x, atanhRe y x⟩

/-- The inverse sine and the inverse cosine of `x + i y` for `x, y ≥ 0`, by the algorithm of Hull,
Fairgrieve and Tang (1997): with `R = |z + 1|`, `S = |z - 1|`, `A = (R + S) / 2` and `B = x / A`,
the result is `(asin re, acos re, im)` where `asin re` is `asin B` (or a formula with `atan` when
`B > 0.6417`), `acos re = π / 2 - asin re` computed directly (`acos B` or `atan`), and
`im = log1p (A - 1 + sqrt ((A - 1) (A + 1)))` (`log (A + sqrt (A ^ 2 - 1))` when `A > 1.5`), with
`A - 1` computed without cancellation. For `y < ε ^ 2`, the limits of these formulas on the real
axis. Used near the branch points, where the C library's own algorithm is not reproduced. -/
def hullAsinAcos (x y : α) : α × α × α :=
  let eps : α := epsilon
  if y < eps * eps then
    if x < 1 then (asin x, acos x, y / rsqrt ((1 - x) * (1 + x)))
    else if x == 1 then (piHalf - rsqrt y, rsqrt y, rsqrt y)
    else
      let am1 := x - 1
      let q := rsqrt (am1 * (x + 1))
      (piHalf, y / q, log1p (am1 + q))
  else
    let r := hypot (x + 1) y
    let s := hypot (x - 1) y
    let a := k 0.5 * (r + s)
    let b := x / a
    let yy := y * y
    let re : α × α :=
      if b ≤ k 0.6417 then (asin b, acos b)
      else if x ≤ 1 then
        let q := rsqrt (k 0.5 * (a + x) * (yy / (r + (x + 1)) + (s + (1 - x))))
        (atan (x / q), atan (q / x))
      else
        let q := y * rsqrt (k 0.5 * ((a + x) / (r + (x + 1)) + (a + x) / (s + (x - 1))))
        (atan (x / q), atan (q / x))
    let im :=
      if a ≤ k 1.5 then
        let am1 :=
          if x < 1 then k 0.5 * (yy / (r + (x + 1)) + yy / (s + (1 - x)))
          else k 0.5 * (yy / (r + (x + 1)) + (s + (x - 1)))
        log1p (am1 + rsqrt (am1 * (a + 1)))
      else log (a + rsqrt (a * a - 1))
    (re.1, re.2, im)

/-- The complex inverse hyperbolic sine of `x + i y` with `x, y ≥ 0`, finite and not both zero, as
the C library's `casinh` before the signs are restored:

* for parts above `1 / ε`: `log (2 z) = clog z + log 2`;
* for `x < ε / 8` and `y ≥ 3 / 2`: `log (y + s) + i atan2 s x` with `s = sqrt ((y - 1) (y + 1))`;
* for `y < ε / 8` and `x ≥ 1 / 2`: `log (x + h) + i y / h` with `h = hypot 1 x`;
* for `x < 1 / 2` and `y < 3 / 2`, near the branch point `i`: Hull et al.'s algorithm
  (`hullAsinAcos y x`), which is not the C library's and can differ from it in the last bits;
* otherwise `clog (z + csqrt ((x - y) (x + y) + 1 + 2 x y i))`. -/
def casinhFirst (x y : α) : Complex α :=
  let eps : α := epsilon
  if 1 / eps ≤ x || 1 / eps ≤ y then
    let l := clog x y
    ⟨l.re + ln2, l.im⟩
  else if decide (x < eps / k 8) && decide (k 1.5 ≤ y) then
    let s := rsqrt ((y - 1) * (y + 1))
    ⟨log (y + s), atan2 s x⟩
  else if decide (y < eps / k 8) && decide (k 0.5 ≤ x) then
    let h := hypot 1 x
    ⟨log (x + h), y / h⟩
  else if decide (x < k 0.5) && decide (y < k 1.5) then
    let h := hullAsinAcos y x
    ⟨h.2.2, h.1⟩
  else
    let w := csqrt ((x - y) * (x + y) + 1) (k 2 * x * y)
    clog (x + w.re) (y + w.im)

/-- The complex inverse hyperbolic sine, as the C library's `casinh` (`casinhFirst` on the absolute
values of the parts, then the signs of the parts). Special values as in Annex G (G.6.2.2). -/
def casinh (x y : α) : Complex α :=
  if isNan x || isNan y then
    if isInf x then ⟨x, nanv⟩
    else if isInf y then ⟨infty, nanv⟩
    else if y == 0 then ⟨nanv, y⟩
    else ⟨nanv, nanv⟩
  else if isInf x then ⟨x, if isInf y then copysign piQuarter y else copysign 0 y⟩
  else if isInf y then ⟨copysign infty x, copysign piHalf y⟩
  else if x == 0 && y == 0 then ⟨x, y⟩
  else
    let r := casinhFirst (fabs x) (fabs y)
    ⟨copysign r.re x, copysign r.im y⟩

/-- The complex inverse hyperbolic cosine, as the C library's `cacosh`. With `A = |y|` and
`B = |x|`:

* for parts above `1 / ε`: `clog |z|` plus `log 2`, with imaginary part `atan2 y x`;
* for `A < ε / 8` and `B ≥ 3 / 2`: `log (B + s) + i atan2 A s` with `s = sqrt ((B - 1) (B + 1))`;
* for `B < ε / 8` and `A ≥ 1 / 2`: `log (A + h) + i atan2 h B` with `h = hypot 1 A`;
* for `A < 1 / 2` and `B < 3 / 2`, near the branch points `± 1`: Hull et al.'s algorithm
  (`hullAsinAcos B A`), which can differ from the C library's in the last bits;
* otherwise `clog (z + w)` (`clog (z - w)` if the sign bit of `x` is set) with
  `w = csqrt ((x - y) (x + y) - 1 + 2 x y i)`.

In the special cases computed on `A` and `B`, the imaginary part `v` becomes `π - v` when the sign
bit of `x` is set, and takes the sign of `y`. Special values as in Annex G (G.6.2.1). -/
def cacosh (x y : α) : Complex α :=
  if isNan x || isNan y then
    if isInf x || isInf y then ⟨infty, nanv⟩
    else if x == 0 then ⟨nanv, piHalf⟩
    else ⟨nanv, nanv⟩
  else if isInf x || isInf y then ⟨infty, atan2 y x⟩
  else
    let a := fabs y
    let b := fabs x
    let eps : α := epsilon
    let finish (u v : α) : Complex α :=
      ⟨u, copysign (if signbit x then piv - v else v) y⟩
    if 1 / eps ≤ a || 1 / eps ≤ b then
      let l := clog b a
      ⟨l.re + ln2, atan2 y x⟩
    else if decide (a < eps / k 8) && decide (k 1.5 ≤ b) then
      let s := rsqrt ((b - 1) * (b + 1))
      finish (log (b + s)) (atan2 a s)
    else if decide (b < eps / k 8) && decide (k 0.5 ≤ a) then
      let h := hypot 1 a
      finish (log (a + h)) (atan2 h b)
    else if decide (a < k 0.5) && decide (b < k 1.5) then
      let h := hullAsinAcos b a
      finish h.2.2 h.2.1
    else
      let w := csqrt ((x - y) * (x + y) - 1) (k 2 * x * y)
      if signbit x then clog (x - w.re) (y - w.im) else clog (x + w.re) (y + w.im)

end ComplexKernel

namespace Complex

open ComplexKernel

variable {α : Type} [ComplexFloat α]

/-- Whether a part is NaN: NumPy's `isnan` on complex numbers. -/
def isNaN (z : Complex α) : Bool := ComplexPart.isNaN z.re || ComplexPart.isNaN z.im

/-- Whether a part is infinite: NumPy's `isinf` on complex numbers. -/
def isInf (z : Complex α) : Bool := ComplexFloat.isInf z.re || ComplexFloat.isInf z.im

/-- Whether both parts are finite: NumPy's `isfinite` on complex numbers. -/
def isFinite (z : Complex α) : Bool := ComplexFloat.isFinite z.re && ComplexFloat.isFinite z.im

/-- Each part rounded to the nearest integer, half to even: NumPy's `rint` (and `round` with
`decimals = 0`) on complex numbers. -/
def rint (z : Complex α) : Complex α := ⟨ComplexFloat.rint z.re, ComplexFloat.rint z.im⟩

/-- `1 / z`, as NumPy's `reciprocal` loop: with `|z.im| ≤ |z.re|`, `r = z.im / z.re`,
`d = z.re + z.im r`, the result is `1 / d - i r / d`; otherwise `r = z.re / z.im`,
`d = z.re r + z.im` and the result is `r / d - i / d`. There is no special case: `1 / 0` is
`NaN + NaN i`. Bit for bit NumPy's. -/
def reciprocal (z : Complex α) : Complex α :=
  if ComplexPart.abs z.im ≤ ComplexPart.abs z.re then
    let r := z.im / z.re
    let d := z.re + z.im * r
    ⟨1 / d, -r / d⟩
  else
    let r := z.re / z.im
    let d := z.re * r + z.im
    ⟨r / d, -1 / d⟩

/-- NumPy's `sign` on complex numbers: `z / |z|` with `|z| = hypot z.re z.im`; `NaN + NaN i` if
`|z|` is NaN or both parts are infinite; `± 1` or `± i` if one part is infinite; `0` if `z = 0`.
Bit for bit NumPy's. -/
def sign (z : Complex α) : Complex α :=
  let a := ComplexFloat.hypot z.re z.im
  if ComplexPart.isNaN a then ⟨nanv, nanv⟩
  else if ComplexFloat.isInf a then
    if ComplexFloat.isInf z.re then
      if ComplexFloat.isInf z.im then ⟨nanv, nanv⟩
      else ⟨if 0 < z.re then 1 else -1, 0⟩
    else ⟨0, if 0 < z.im then 1 else -1⟩
  else if a == 0 then ⟨0, 0⟩
  else ⟨z.re / a, z.im / a⟩

/-- The complex exponential (the C library's `cexp`, `ComplexKernel.cexp`). Bit for bit NumPy's on
`complex64`; on `complex128` a part can differ in the last bits, for about one argument in a
thousand, because NumPy's `cexp` uses `sincos` (see the module docstring). -/
def exp (z : Complex α) : Complex α := cexp z.re z.im

/-- The principal logarithm (the C library's `clog`, `ComplexKernel.clog`): the branch cut is the
negative real axis, `log (-1 + 0 i) = π i` and `log (-1 - 0 i) = -π i`. Near the unit circle the
real part comes from `log1p`, so a few arguments in a hundred get a real part one or two ULPs apart
from NumPy's (see the module docstring). -/
def log (z : Complex α) : Complex α := clog z.re z.im

/-- The principal square root (the C library's `csqrt`, `ComplexKernel.csqrt`): the result has a
nonnegative real part and the sign of `z.im` on the imaginary part. Bit for bit NumPy's. -/
def sqrt (z : Complex α) : Complex α := csqrt z.re z.im

/-- The hyperbolic sine (the C library's `csinh`, `ComplexKernel.csinh`). Bit for bit NumPy's on
`complex64`; on `complex128` see `Complex.exp`. -/
def sinh (z : Complex α) : Complex α := csinh z.re z.im

/-- The hyperbolic cosine (the C library's `ccosh`, `ComplexKernel.ccosh`). Bit for bit NumPy's on
`complex64`; on `complex128` see `Complex.exp`. -/
def cosh (z : Complex α) : Complex α := ccosh z.re z.im

/-- The hyperbolic tangent (the C library's `ctanh`, `ComplexKernel.ctanh`). Bit for bit NumPy's on
`complex64`; on `complex128` see `Complex.exp`. -/
def tanh (z : Complex α) : Complex α := ctanh z.re z.im

/-- The sine: `sin z = -i sinh (i z)` (Annex G), except that when `z.re` is not finite and `z.im` is
infinite the imaginary part is `+∞`, as in the C library's `csin`. Accuracy as `Complex.sinh`. -/
def sin (z : Complex α) : Complex α :=
  let w := csinh (-z.im) z.re
  if !ComplexFloat.isFinite z.re && ComplexFloat.isInf z.im then ⟨w.im, infty⟩
  else ⟨w.im, -w.re⟩

/-- The cosine: `cos z = cosh (i z)` (Annex G), bit for bit as the C library's `ccos`. Accuracy as
`Complex.cosh`. -/
def cos (z : Complex α) : Complex α := ccosh (-z.im) z.re

/-- The tangent: `tan z = -i tanh (i z)` (Annex G), bit for bit as the C library's `ctan`. Accuracy
as `Complex.tanh`. -/
def tan (z : Complex α) : Complex α :=
  let w := ctanh (-z.im) z.re
  ⟨w.im, -w.re⟩

/-- The inverse hyperbolic sine (the C library's `casinh`, `ComplexKernel.casinh`), with branch cuts
on the imaginary axis beyond `± i`. It follows the C library operation by operation except near the
branch points (`|z.re| < 1 / 2`, `|z.im| < 3 / 2`), where it uses Hull et al.'s algorithm; with the
`log1p` of `Complex.log`, it is within a few ULPs of NumPy's. -/
def asinh (z : Complex α) : Complex α := ComplexKernel.casinh z.re z.im

/-- The inverse hyperbolic cosine (the C library's `cacosh`, `ComplexKernel.cacosh`), with a branch
cut on the real axis below `1`. It follows the C library operation by operation except near the
branch points (`|z.re| < 3 / 2`, `|z.im| < 1 / 2`), where it uses Hull et al.'s algorithm; within a
few ULPs of NumPy's. -/
def acosh (z : Complex α) : Complex α := ComplexKernel.cacosh z.re z.im

/-- The inverse hyperbolic tangent (the C library's `catanh`, `ComplexKernel.catanh`), with branch
cuts on the real axis beyond `± 1`. The real part comes from `log1p`, so a few arguments in a
hundred get a result one ULP apart from NumPy's. -/
def atanh (z : Complex α) : Complex α := catanh z.re z.im

/-- The inverse sine: `asin z = -i asinh (i z)` (Annex G), bit for bit as the C library's `casin`,
except for `z = ± ∞ + NaN i`, where the C library gets `NaN + ∞ i` from the sign of the NaN `-z.im`,
which Lean's floats do not have. Accuracy as `Complex.asinh`. -/
def asin (z : Complex α) : Complex α :=
  if ComplexFloat.isInf z.re && ComplexPart.isNaN z.im then ⟨nanv, infty⟩
  else
    let w := ComplexKernel.casinh (-z.im) z.re
    ⟨w.im, -w.re⟩

/-- The inverse cosine: `acos z = -i acosh z` if the sign bit of `z.im` is clear, `i acosh z`
otherwise, bit for bit as the C library's `cacos`. Accuracy as `Complex.acosh`. -/
def acos (z : Complex α) : Complex α :=
  let h := ComplexKernel.cacosh z.re z.im
  if ComplexFloat.signbit z.im then ⟨-h.im, h.re⟩ else ⟨h.im, -h.re⟩

/-- The inverse tangent (the C library's `catan`, `ComplexKernel.catan`). Accuracy as
`Complex.atanh`. -/
def atan (z : Complex α) : Complex α := catan z.re z.im

/-- NumPy's `expm1` on complex numbers (`nc_expm1`): with `a = sin (y / 2)`, the result is
`expm1 x cos y - 2 a ^ 2 + i exp x sin y`. With `Float.expm1` (correctly rounded, unlike the C
library's), the real part can differ from NumPy's by a few ULPs of the larger part when it cancels.
-/
def expm1 (z : Complex α) : Complex α :=
  let a := ComplexFloat.sin (z.im / k 2)
  ⟨ComplexFloat.expm1 z.re * ComplexFloat.cos z.im - k 2 * a * a,
    ComplexFloat.exp z.re * ComplexFloat.sin z.im⟩

/-- NumPy's `log1p` on complex numbers (`nc_log1p`): `log (hypot (x + 1) y) + i atan2 y (x + 1)`.
Bit for bit NumPy's. -/
def log1p (z : Complex α) : Complex α :=
  let l := ComplexFloat.hypot (z.re + 1) z.im
  ⟨ComplexFloat.log l, ComplexFloat.atan2 z.im (z.re + 1)⟩

/-- NumPy's `log2` on complex numbers (`nc_log2`): both parts of `Complex.log z` multiplied by
`log2 e` rounded to the format. Accuracy as `Complex.log`. -/
def log2 (z : Complex α) : Complex α :=
  let l := log z
  let c : α := k (.ofBits 0x3FF71547652B82FE)
  ⟨l.re * c, l.im * c⟩

/-- NumPy's `log10` on complex numbers (`nc_log10`): both parts of `Complex.log z` multiplied by
`log10 e` rounded to the format. Accuracy as `Complex.log`. -/
def log10 (z : Complex α) : Complex α :=
  let l := log z
  let c : α := k (.ofBits 0x3FDBCB7B1526E50E)
  ⟨l.re * c, l.im * c⟩

/-- The product of NumPy's `npy_cpow`, without fused multiply-add:
`(z.re w.re - z.im w.im) + (z.re w.im + z.im w.re) i`. -/
def mulPlain (z w : Complex α) : Complex α :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- `1 / w` by Smith's algorithm, operation by operation as NumPy's `npy_cpow` divides `1` by `w`
for negative integer exponents. -/
def recipSmith (w : Complex α) : Complex α :=
  let abr := ComplexPart.abs w.re
  let abi := ComplexPart.abs w.im
  if abi ≤ abr then
    if abr == 0 && abi == 0 then ⟨1 / abr, 0 / abr⟩
    else
      let rat := w.im / w.re
      let scl := 1 / (w.re + w.im * rat)
      ⟨(1 + 0 * rat) * scl, (0 - 1 * rat) * scl⟩
  else
    let rat := w.re / w.im
    let scl := 1 / (w.im + w.re * rat)
    ⟨(1 * rat + 0) * scl, (0 * rat - 1) * scl⟩

/-- `acc` times the powers `p, p ^ 2, p ^ 4, …` that correspond to the bits of `n` from the bit
`mask` on, by binary powering as NumPy's `npy_cpow`: the power is squared after each bit, except
after the last one. `fuel` bounds the number of bits. -/
def powBinary (acc p : Complex α) (n mask : Nat) : Nat → Complex α
  | 0 => acc
  | fuel + 1 =>
    let acc := if n &&& mask != 0 then mulPlain acc p else acc
    if n < 2 * mask then acc else powBinary acc (mulPlain p p) n (2 * mask) fuel

/-- NumPy's `power` on complex numbers (`npy_cpow`):

* `z ^ 0 = 1`; `0 ^ w = 0` if `w.re > 0` and `NaN + NaN i` otherwise;
* for a real integer exponent `n` with `|n| < 100`: `z`, `z z`, `(z z) z` for `n = 1, 2, 3`, binary
  powering otherwise, and `1 / z ^ |n|` (Smith's division) for negative `n`, all with the product
  without fused multiply-add;
* otherwise `exp (w log z)`, as the C library's `cpow` (`Complex.exp` of the product, without fused
  multiply-add, of `w` and `Complex.log z`).

Accuracy as `Complex.exp` and `Complex.log`. NaNs created inside the computation (as `0 * ∞`) carry
a sign in NumPy and not in Lean. -/
def pow (z w : Complex α) : Complex α :=
  if w.re == 0 && w.im == 0 then ⟨1, 0⟩
  else if z.re == 0 && z.im == 0 then
    if 0 < w.re then ⟨0, 0⟩ else ⟨nanv, nanv⟩
  else
    let n := w.re
    if w.im == 0 && ComplexFloat.rint n == n && ComplexPart.abs n < k 100 then
      if n == 1 then z
      else if n == k 2 then mulPlain z z
      else if n == k 3 then mulPlain (mulPlain z z) z
      else
        let m : Nat := (ComplexFloat.toFloat (ComplexPart.abs n)).toUInt64.toNat
        let r := powBinary ⟨1, 0⟩ z m 1 8
        if n < 0 then recipSmith r else r
    else exp (mulPlain w (log z))

/-! ### NumPy's order on complex numbers -/

/-- NumPy's `<` on complex numbers (`CLT`): lexicographic, with NaN parts making the comparison of
the real parts false: `(z.re < w.re ∧ z.im, w.im not NaN) ∨ (z.re = w.re ∧ z.im < w.im)`. -/
def lt (z w : Complex α) : Bool :=
  (decide (z.re < w.re) && !ComplexPart.isNaN z.im && !ComplexPart.isNaN w.im) ||
    (z.re == w.re && decide (z.im < w.im))

/-- NumPy's `≤` on complex numbers (`CLE`):
`(z.re < w.re ∧ z.im, w.im not NaN) ∨ (z.re = w.re ∧ z.im ≤ w.im)`. -/
def le (z w : Complex α) : Bool :=
  (decide (z.re < w.re) && !ComplexPart.isNaN z.im && !ComplexPart.isNaN w.im) ||
    (z.re == w.re && decide (z.im ≤ w.im))

/-- NumPy's order on complex numbers: `z < w` is `Complex.lt z w`. -/
instance : LT (Complex α) := ⟨fun z w => lt z w = true⟩

/-- NumPy's order on complex numbers: `z ≤ w` is `Complex.le z w`. -/
instance : LE (Complex α) := ⟨fun z w => le z w = true⟩

instance : DecidableLT (Complex α) := fun z w => inferInstanceAs (Decidable (lt z w = true))
instance : DecidableLE (Complex α) := fun z w => inferInstanceAs (Decidable (le z w = true))

/-- NumPy's `maximum` on complex numbers: `z` if a part of `z` is NaN or `w ≤ z` in NumPy's order
(`CGE`), otherwise `w`. NaNs propagate, and on ties the result is `z`. -/
def maximum (z w : Complex α) : Complex α :=
  if ComplexPart.isNaN z.re || ComplexPart.isNaN z.im || le w z then z else w

/-- NumPy's `minimum` on complex numbers: `z` if a part of `z` is NaN or `z ≤ w` (`CLE`), otherwise
`w`. -/
def minimum (z w : Complex α) : Complex α :=
  if ComplexPart.isNaN z.re || ComplexPart.isNaN z.im || le z w then z else w

end Complex

end Numeric
