/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Scalar.Float
public import Numeric.Scalar.Ops.Impl

/-!
# Elementwise functions on scalars

The elementwise functions of the array API apply to some data types only: `sin` to floating-point
numbers, `bitwise_and` to integers and booleans, … This file gives each family of functions a class,
with instances for the element types where NumPy defines them.

* `NumOps α`: the functions on real numbers whose definition depends on the type: `abs`, `floor`,
  `ceil`, `trunc`, `round`, `isnan`, `isinf`, `isfinite`, `floorDivide`, `remainder`, `pow`.
  Instances: the integer types `Int8`, …, `UInt64`, and `Float32`, `Float`.
* `FloatOps α`: the functions on floating-point numbers only: `sqrt`, `exp`, `log`, the
  trigonometric and hyperbolic functions, `atan2`, `hypot`, `copysign`, `nextafter`, `logaddexp`,
  `signbit`, … Instances: `Float32`, `Float`.
* `BitOps α`: `bitwiseAnd`, `bitwiseOr`, `bitwiseXor`, `bitwiseInvert`. Instances: the integer
  types, and `Bool`, where they are the logical operations, as in NumPy.
* `ShiftOps α`: `leftShift` and `rightShift`. Instances: the integer types.

The functions whose NumPy definition only uses comparisons are defined once for all types, in the
namespace `Scalar`: `Scalar.maximum`, `Scalar.minimum`, `Scalar.sign` and `Scalar.clip`. They test
for NaN with `!(x == x)`, which holds exactly for NaN floats and never for integers. `sign` and
`clip` are specifications, whose code `signImpl` and `clipImpl` (`Numeric.Scalar.Ops.Impl`) selects
without branches.
-/

@[expose] public section

universe u

namespace Numeric

/-- NumPy's elementwise functions on real numbers whose definition depends on the element type.
Instances: the integer types and the floating-point types. -/
class NumOps (α : Type u) where
  /-- The absolute value. On signed integers it wraps around, as in NumPy: the absolute value of the
  smallest integer is itself. -/
  abs : α → α
  /-- The largest integer `≤ x`. The identity on integers. -/
  floor : α → α
  /-- The smallest integer `≥ x`. The identity on integers. -/
  ceil : α → α
  /-- The integer part of `x`, rounding towards zero. The identity on integers. -/
  trunc : α → α
  /-- The nearest integer, half to even (NumPy's `round` with `decimals = 0`). The identity on
  integers. -/
  round : α → α
  /-- Whether `x` is NaN. Always false on integers. -/
  isnan : α → Bool
  /-- Whether `x` is infinite. Always false on integers. -/
  isinf : α → Bool
  /-- Whether `x` is neither infinite nor NaN. Always true on integers. -/
  isfinite : α → Bool
  /-- Python's `a // b`: the floor of `a / b`. On integers, `0` when `b = 0`, as in NumPy. -/
  floorDivide : α → α → α
  /-- Python's `a % b`: `a - floorDivide a b * b`, with the sign of `b`. On integers, `0` when
  `b = 0`, as in NumPy. -/
  remainder : α → α → α
  /-- `a` to the power `b`. On integers, the power wraps around; NumPy rejects negative integer
  exponents, for which this function returns `1`. -/
  pow : α → α → α

/-- NumPy's elementwise functions on floating-point numbers. Instances: `Float32` and `Float`. -/
class FloatOps (α : Type u) extends NumOps α where
  /-- The floating-point number nearest to `n`. -/
  ofNat : Nat → α
  /-- The square root, correctly rounded. -/
  sqrt : α → α
  /-- The exponential. -/
  exp : α → α
  /-- `exp x - 1`, accurate for `x` near `0`. -/
  expm1 : α → α
  /-- The natural logarithm. -/
  log : α → α
  /-- `log (1 + x)`, accurate for `x` near `0`. -/
  log1p : α → α
  /-- The base-2 logarithm. -/
  log2 : α → α
  /-- The base-10 logarithm. -/
  log10 : α → α
  /-- The sine. -/
  sin : α → α
  /-- The cosine. -/
  cos : α → α
  /-- The tangent. -/
  tan : α → α
  /-- The inverse sine. -/
  asin : α → α
  /-- The inverse cosine. -/
  acos : α → α
  /-- The inverse tangent. -/
  atan : α → α
  /-- The hyperbolic sine. -/
  sinh : α → α
  /-- The hyperbolic cosine. -/
  cosh : α → α
  /-- The hyperbolic tangent. -/
  tanh : α → α
  /-- The inverse hyperbolic sine. -/
  asinh : α → α
  /-- The inverse hyperbolic cosine. -/
  acosh : α → α
  /-- The inverse hyperbolic tangent. -/
  atanh : α → α
  /-- `atan2 y x`: the angle of the point `(x, y)`, in `[-π, π]`. -/
  atan2 : α → α → α
  /-- `sqrt (x ^ 2 + y ^ 2)`, without undue overflow. -/
  hypot : α → α → α
  /-- `x` with the sign of `y`. -/
  copysign : α → α → α
  /-- The floating-point number next to `x` in the direction of `y`. -/
  nextafter : α → α → α
  /-- `log (exp x + exp y)`. -/
  logaddexp : α → α → α
  /-- Whether the sign bit is set: true for negative numbers and `-0.0`. -/
  signbit : α → Bool

/-- NumPy's bitwise functions. Instances: the integer types, and `Bool`, where they are the logical
operations. -/
class BitOps (α : Type u) where
  /-- Bitwise and. -/
  bitwiseAnd : α → α → α
  /-- Bitwise or. -/
  bitwiseOr : α → α → α
  /-- Bitwise exclusive or. -/
  bitwiseXor : α → α → α
  /-- Bitwise not. -/
  bitwiseInvert : α → α

/-- NumPy's shifts. Instances: the integer types. -/
class ShiftOps (α : Type u) where
  /-- `a` shifted left by `b` bits; `0` if `b` is negative or at least the number of bits, as in
  NumPy. -/
  leftShift : α → α → α
  /-- `a` shifted right by `b` bits, arithmetically for signed types; if `b` is negative or at least
  the number of bits, `-1` for negative `a` and `0` otherwise, as in NumPy. -/
  rightShift : α → α → α

namespace Scalar

variable {α : Type u}

/-- NumPy's `maximum`: `a` if `a > b` or `a` is NaN, otherwise `b`. NaNs propagate, and on ties
(`-0.0` and `0.0`) the result is `b`, as in NumPy. -/
def maximum [LT α] [DecidableLT α] [BEq α] (a b : α) : α :=
  if decide (b < a) || !(a == a) then a else b

/-- NumPy's `minimum`: `a` if `a < b` or `a` is NaN, otherwise `b`. -/
def minimum [LT α] [DecidableLT α] [BEq α] (a b : α) : α :=
  if decide (a < b) || !(a == a) then a else b

/-- NumPy's `sign`: `1` for positive numbers, `-1` for negative ones, `0` for zeros (`sign (-0.0)`
is `0.0`), NaN for NaN. This is the specification; the code is `signImpl` (`sign_eq_signImpl`). -/
noncomputable def sign [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] [Neg α] (x : α) : α :=
  if 0 < x then 1 else if x < 0 then -1 else if x == 0 then 0 else x

/-- The code of `sign` computes `sign`. -/
@[csimp] theorem sign_eq_signImpl : @sign = @signImpl := by
  funext α _ _ _ _ _ _ x
  rfl

/-- The array API's `clip`: `lo` if `x < lo`, otherwise `hi` if `x > hi`, otherwise `x`; NaN if `x`,
`lo` or `hi` is NaN. When `lo > hi` the result is `hi`. On ties, `x` stays: `clip (-0.0) 0.0 1.0` is
`-0.0`. This is the specification; the code is `clipImpl` (`clip_eq_clipImpl`). -/
noncomputable def clip [LE α] [DecidableLE α] [BEq α] (x lo hi : α) : α :=
  let m := if decide (lo ≤ x) || !(x == x) then x else lo
  if decide (m ≤ hi) || !(m == m) then m else hi

/-- The code of `clip` computes `clip`. -/
@[csimp] theorem clip_eq_clipImpl : @clip = @clipImpl := by
  funext α _ _ _ x lo hi
  rfl

/-- `a ^ n` by repeated squaring. -/
def powNat [Mul α] [OfNat α 1] (a : α) (n : Nat) : α :=
  if _h : n = 0 then 1
  else
    let p := powNat (a * a) (n / 2)
    if n % 2 = 1 then a * p else p
termination_by n
decreasing_by lia

/-- Python's `a // b` on an integer type with truncating division: `0` when `b = 0`. -/
def intFloorDivide [Div α] [Mod α] [Sub α] [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1]
    (a b : α) : α :=
  if b == 0 then 0
  else if !(a % b == 0) && decide (a % b < 0) != decide (b < 0) then a / b - 1
  else a / b

/-- Python's `a % b` on an integer type with truncating remainder: `0` when `b = 0`. -/
def intRemainder [Mod α] [Add α] [LT α] [DecidableLT α] [BEq α] [OfNat α 0] (a b : α) : α :=
  if b == 0 then 0
  else if !(a % b == 0) && decide (a % b < 0) != decide (b < 0) then a % b + b
  else a % b

/-- NumPy's `left_shift` on an integer type with `bits` bits. -/
def intLeftShift [ShiftLeft α] [LT α] [DecidableLT α] [OfNat α 0] (bits a b : α) : α :=
  if decide (b < 0) || !decide (b < bits) then 0 else a <<< b

/-- NumPy's `right_shift` on an integer type with `bits` bits. -/
def intRightShift [ShiftRight α] [LT α] [DecidableLT α] [OfNat α 0] [OfNat α 1] [Neg α]
    (bits a b : α) : α :=
  if decide (b < 0) || !decide (b < bits) then (if a < 0 then -1 else 0) else a >>> b

end Scalar

/-- The `NumOps` of an integer type, given the conversion of nonnegative exponents to natural
numbers. -/
@[reducible] def NumOps.ofInt {α : Type u} [Add α] [Sub α] [Mul α] [Div α] [Mod α] [Neg α] [LT α]
    [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] (toNat : α → Nat) : NumOps α where
  abs x := if x < 0 then -x else x
  floor x := x
  ceil x := x
  trunc x := x
  round x := x
  isnan _ := false
  isinf _ := false
  isfinite _ := true
  floorDivide := Scalar.intFloorDivide
  remainder := Scalar.intRemainder
  pow a b := Scalar.powNat a (toNat b)

instance : NumOps Int8 := .ofInt Int8.toNatClampNeg
instance : NumOps Int16 := .ofInt Int16.toNatClampNeg
instance : NumOps Int32 := .ofInt Int32.toNatClampNeg
instance : NumOps Int64 := .ofInt Int64.toNatClampNeg
instance : NumOps UInt8 := .ofInt UInt8.toNat
instance : NumOps UInt16 := .ofInt UInt16.toNat
instance : NumOps UInt32 := .ofInt UInt32.toNat
instance : NumOps UInt64 := .ofInt UInt64.toNat

/-- The `BitOps` of a type with `&&&`, `|||`, `^^^` and `~~~`. -/
@[reducible] def BitOps.ofOps {α : Type u} [AndOp α] [OrOp α] [XorOp α] [Complement α] :
    BitOps α where
  bitwiseAnd := (· &&& ·)
  bitwiseOr := (· ||| ·)
  bitwiseXor := (· ^^^ ·)
  bitwiseInvert := (~~~ ·)

instance : BitOps Int8 := .ofOps
instance : BitOps Int16 := .ofOps
instance : BitOps Int32 := .ofOps
instance : BitOps Int64 := .ofOps
instance : BitOps UInt8 := .ofOps
instance : BitOps UInt16 := .ofOps
instance : BitOps UInt32 := .ofOps
instance : BitOps UInt64 := .ofOps

/-- On booleans, the bitwise functions are the logical ones (`BitOps.bitwiseAnd_bool`, …). The
binary ones compute on the bytes `0` and `1` of `Bool.toUInt8`: the compiled code of `&&`, `||` and
`xor` branches on the entries, which costs a mispredicted branch per entry of random arrays. -/
instance : BitOps Bool where
  bitwiseAnd a b := (a.toUInt8 &&& b.toUInt8) == 1
  bitwiseOr a b := (a.toUInt8 ||| b.toUInt8) == 1
  bitwiseXor a b := (a.toUInt8 ^^^ b.toUInt8) == 1
  bitwiseInvert := (! ·)

/-- The `ShiftOps` of an integer type with `bits` bits. -/
@[reducible] def ShiftOps.ofInt {α : Type u} [ShiftLeft α] [ShiftRight α] [LT α] [DecidableLT α]
    [OfNat α 0] [OfNat α 1] [Neg α] (bits : α) : ShiftOps α where
  leftShift := Scalar.intLeftShift bits
  rightShift := Scalar.intRightShift bits

instance : ShiftOps Int8 := .ofInt 8
instance : ShiftOps Int16 := .ofInt 16
instance : ShiftOps Int32 := .ofInt 32
instance : ShiftOps Int64 := .ofInt 64
instance : ShiftOps UInt8 := .ofInt 8
instance : ShiftOps UInt16 := .ofInt 16
instance : ShiftOps UInt32 := .ofInt 32
instance : ShiftOps UInt64 := .ofInt 64

/-- The code of `Float.floorDivide` computes `Float.floorDivide`. -/
@[csimp] theorem Float.floorDivide_eq_floorDivideImpl :
    @Float.floorDivide = @Float.floorDivideImpl := by
  funext a b
  simp only [Float.floorDivide, Float.divmod, Float.floorDivideImpl]
  by_cases hb : (b == 0) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (Float.fmod a b == 0) = true
    · simp [hm]
    · by_cases hs : (decide (b < 0) != decide (Float.fmod a b < 0)) = true
      · simp only [hm, hs, Bool.not_false, Bool.and_self, ↓reduceIte]
      · simp only [hm, hs, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-- The code of `Float.remainder` computes `Float.remainder`. -/
@[csimp] theorem Float.remainder_eq_remainderImpl : @Float.remainder = @Float.remainderImpl := by
  funext a b
  simp only [Float.remainder, Float.divmod, Float.remainderImpl]
  by_cases hb : (b == 0) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (Float.fmod a b == 0) = true
    · simp [hm]
    · by_cases hs : (decide (b < 0) != decide (Float.fmod a b < 0)) = true
      · simp only [hm, hs, Bool.not_false, ↓reduceIte]
      · simp only [hm, hs, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- The code of `Float32.floorDivide` computes `Float32.floorDivide`. -/
@[csimp] theorem Float32.floorDivide_eq_floorDivideImpl :
    @Float32.floorDivide = @Float32.floorDivideImpl := by
  funext a b
  simp only [Float32.floorDivide, Float32.divmod, Float32.floorDivideImpl]
  by_cases hb : (b == 0) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (Float32.fmod a b == 0) = true
    · simp [hm]
    · by_cases hs : (decide (b < 0) != decide (Float32.fmod a b < 0)) = true
      · simp only [hm, hs, Bool.not_false, Bool.and_self, ↓reduceIte]
      · simp only [hm, hs, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-- The code of `Float32.remainder` computes `Float32.remainder`. -/
@[csimp] theorem Float32.remainder_eq_remainderImpl :
    @Float32.remainder = @Float32.remainderImpl := by
  funext a b
  simp only [Float32.remainder, Float32.divmod, Float32.remainderImpl]
  by_cases hb : (b == 0) = true
  · simp only [hb, ↓reduceIte]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (Float32.fmod a b == 0) = true
    · simp [hm]
    · by_cases hs : (decide (b < 0) != decide (Float32.fmod a b < 0)) = true
      · simp only [hm, hs, Bool.not_false, ↓reduceIte]
      · simp only [hm, hs, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- The C library's functions on `Float`, completed by `Numeric.Float`. -/
instance : FloatOps Float where
  abs := Float.abs
  floor := Float.floor
  ceil := Float.ceil
  trunc := Float.trunc
  round := Float.rint
  isnan := Float.isNaN
  isinf := Float.isInf
  isfinite := Float.isFinite
  floorDivide := Float.floorDivide
  remainder := Float.remainder
  pow := Float.pow
  ofNat := Float.ofNat
  sqrt := Float.sqrt
  exp := Float.exp
  expm1 := Float.expm1
  log := Float.log
  log1p := Float.log1p
  log2 := Float.log2
  log10 := Float.log10
  sin := Float.sin
  cos := Float.cos
  tan := Float.tan
  asin := Float.asin
  acos := Float.acos
  atan := Float.atan
  sinh := Float.sinh
  cosh := Float.cosh
  tanh := Float.tanh
  asinh := Float.asinh
  acosh := Float.acosh
  atanh := Float.atanh
  atan2 := Float.atan2
  hypot := Float.hypot
  copysign := Float.copysign
  nextafter := Float.nextafter
  logaddexp := Float.logaddexp
  signbit := Float.signbit

/-- The C library's functions on `Float32`, completed by `Numeric.Float32`. -/
instance : FloatOps Float32 where
  abs := Float32.abs
  floor := Float32.floor
  ceil := Float32.ceil
  trunc := Float32.trunc
  round := Float32.rint
  isnan := Float32.isNaN
  isinf := Float32.isInf
  isfinite := Float32.isFinite
  floorDivide := Float32.floorDivide
  remainder := Float32.remainder
  pow := Float32.pow
  ofNat := Float32.ofNat
  sqrt := Float32.sqrt
  exp := Float32.exp
  expm1 := Float32.expm1
  log := Float32.log
  log1p := Float32.log1p
  log2 := Float32.log2
  log10 := Float32.log10
  sin := Float32.sin
  cos := Float32.cos
  tan := Float32.tan
  asin := Float32.asin
  acos := Float32.acos
  atan := Float32.atan
  sinh := Float32.sinh
  cosh := Float32.cosh
  tanh := Float32.tanh
  asinh := Float32.asinh
  acosh := Float32.acosh
  atanh := Float32.atanh
  atan2 := Float32.atan2
  hypot := Float32.hypot
  copysign := Float32.copysign
  nextafter := Float32.nextafter
  logaddexp := Float32.logaddexp
  signbit := Float32.signbit

end Numeric
