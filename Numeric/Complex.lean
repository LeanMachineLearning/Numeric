/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne

The functions `div` and `abs` of this file are translated to Lean from NumPy 2.5.5 and modified.
The original code is in `numpy/_core/src/umath/loops.c.src` and
`numpy/_core/src/umath/loops_unary_complex.dispatch.c.src`, which this notice covers:
Copyright (c) 2005-2025, NumPy Developers. All rights reserved.
It is released under the BSD 3-Clause license, reproduced in the file LICENSES/NumPy.txt.
-/
module

public import Numeric.Pairwise
public import Numeric.Storage
public import Numeric.Properties.Storage

/-!
# Complex numbers

`Complex α` is the type of complex numbers whose real and imaginary parts have type `α`. The complex
data types of the array API standard are `Complex64 := Complex Float32` (`complex64`) and
`Complex128 := Complex Float` (`complex128`).

The arithmetic is NumPy's, as computed by its SIMD loops on CPUs with fused multiply-add (x86-64
with AVX2 and FMA3, AArch64), which arrays go through:

* `+`, `-` and negation act on the real and the imaginary parts.
* The product of `a + bi` and `c + di` is `fma(a, c, -(b * d)) + fma(a, d, b * c) i` (`re_mul`,
  `im_mul`). On CPUs without FMA, NumPy computes `(ac - bd) + (ad + bc) i`, which can differ in the
  last bit, and in overflow.
* Division is Smith's algorithm, with NumPy's handling of a zero divisor (`Complex.div`).
* The absolute value is not C's `hypot`, which NumPy calls only in its scalar loop (for an output
  that overlaps the input): it is `larger * sqrt(fma(r, r, 1))` with `r = smaller / larger`, after
  sending infinite parts to `inf` and NaN parts to NaN (`Complex.abs`).

The operations on the parts that this needs beyond `+ - * /` and the comparisons are those of the
class `ComplexPart`, with instances for `Float` and `Float32`. The theorems of this file hold for any
part type.
-/

@[expose] public section

universe u

namespace Numeric

/-- The operations on the parts of complex numbers that NumPy's complex arithmetic uses besides the
arithmetic operators and the comparisons: fused multiply-add, absolute value, square root, a test for
NaN, and the infinity. -/
class ComplexPart (α : Type u) where
  /-- `fma x y z` is `x * y + z`, rounded once. -/
  fma : α → α → α → α
  /-- The absolute value, as C's `fabs`: it clears the sign bit. -/
  abs : α → α
  /-- The square root. -/
  sqrt : α → α
  /-- Whether the number is a NaN. -/
  isNaN : α → Bool
  /-- Positive infinity. -/
  inf : α

instance : ComplexPart Float := ⟨Float.fma, Float.abs, Float.sqrt, Float.isNaN, Float.inf⟩
instance : ComplexPart Float32 := ⟨Float32.fma, Float32.abs, Float32.sqrt, Float32.isNaN, Float32.inf⟩

/-- A complex number with real and imaginary parts of type `α`. -/
structure Complex (α : Type u) where
  /-- The real part. -/
  re : α
  /-- The imaginary part. -/
  im : α
deriving DecidableEq, Repr, Inhabited

/-- NumPy's `complex64`: complex numbers with `float32` parts. -/
abbrev Complex64 := Complex Float32

/-- NumPy's `complex128`: complex numbers with `float64` parts. -/
abbrev Complex128 := Complex Float

namespace Complex

variable {α : Type u}

instance : Storage (Complex α) := Storage.array (Complex α)

@[ext] theorem ext {z w : Complex α} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

/-- The complex number with real part `x` and imaginary part `0`. -/
def ofReal [Zero α] (x : α) : Complex α := ⟨x, 0⟩

/-- The imaginary unit. -/
def I [Zero α] [One α] : Complex α := ⟨0, 1⟩

instance [Zero α] : Zero (Complex α) := ⟨⟨0, 0⟩⟩
instance [Zero α] [One α] : One (Complex α) := ⟨⟨1, 0⟩⟩

@[simp] theorem re_zero [Zero α] : (0 : Complex α).re = 0 := rfl
@[simp] theorem im_zero [Zero α] : (0 : Complex α).im = 0 := rfl
@[simp] theorem re_one [Zero α] [One α] : (1 : Complex α).re = 1 := rfl
@[simp] theorem im_one [Zero α] [One α] : (1 : Complex α).im = 0 := rfl

/-- Equality of the real parts and of the imaginary parts, compared with `==`: as for floats, a
complex number with a NaN part is not `==` to itself. -/
instance [BEq α] : BEq (Complex α) := ⟨fun z w => z.re == w.re && z.im == w.im⟩

/-- The complex conjugate: the imaginary part is negated, so that the conjugate of `1 + 0i` is
`1 - 0i`, as in NumPy. -/
def conj [Neg α] (z : Complex α) : Complex α := ⟨z.re, -z.im⟩

instance [Neg α] : Neg (Complex α) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance [Add α] : Add (Complex α) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩

/-- NumPy sums the real and imaginary parts of complex numbers with 4 accumulators each, from the
start of the parts: `-0.0 - 0.0i` for floating-point parts. -/
instance [PairwiseSumOps α] : PairwiseSumOps (Complex α) :=
  ⟨⟨PairwiseSumOps.start, PairwiseSumOps.start⟩, 4, by decide⟩
instance [Sub α] : Sub (Complex α) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩

/-- The product, as NumPy computes it with fused multiply-adds:
`(a + bi)(c + di) = fma(a, c, -(b * d)) + fma(a, d, b * c) i`. -/
instance [Mul α] [Neg α] [ComplexPart α] : Mul (Complex α) :=
  ⟨fun z w => ⟨ComplexPart.fma z.re w.re (-(z.im * w.im)), ComplexPart.fma z.re w.im (z.im * w.re)⟩⟩

/-- The quotient `z / w` by Smith's algorithm, as in NumPy's division loop. With `w = c + di`:

* if `|c| ≥ |d|` and `c = d = 0`, the parts of `z` are divided by `|c| = +0`;
* if `|c| ≥ |d|` otherwise, with `r = d / c` and `s = 1 / (c + d * r)`, the quotient is
  `(z.re + z.im * r) * s + (z.im - z.re * r) * s i`;
* if `|c| < |d|` or one of them is NaN, with `r = c / d` and `s = 1 / (d + c * r)`, the quotient is
  `(z.re * r + z.im) * s + (z.im * r - z.re) * s i`. -/
def div [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [BEq α] [Zero α] [One α]
    [ComplexPart α] (z w : Complex α) : Complex α :=
  let cAbs := ComplexPart.abs w.re
  let dAbs := ComplexPart.abs w.im
  if dAbs ≤ cAbs then
    if cAbs == 0 && dAbs == 0 then ⟨z.re / cAbs, z.im / cAbs⟩
    else
      let r := w.im / w.re
      let s := 1 / (w.re + w.im * r)
      ⟨(z.re + z.im * r) * s, (z.im - z.re * r) * s⟩
  else
    let r := w.re / w.im
    let s := 1 / (w.im + w.re * r)
    ⟨(z.re * r + z.im) * s, (z.im * r - z.re) * s⟩

instance [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [BEq α] [Zero α] [One α]
    [ComplexPart α] : Div (Complex α) := ⟨div⟩

/-- The absolute value, as NumPy's SIMD loop computes it. With `x = |z.re|` and `y = |z.im|`, after
replacing both by `inf` if one of them is infinite, and otherwise by NaN if one of them is NaN, let
`l` be the larger and `m` the smaller. The result is `sqrt(fma(r, r, 1)) * l`, where `r = m / l`,
or `r = 0` if `l = 0` or `m = inf`. -/
def abs [Mul α] [Div α] [LT α] [DecidableLT α] [BEq α] [Zero α] [One α] [ComplexPart α]
    (z : Complex α) : α :=
  let x := ComplexPart.abs z.re
  let y := ComplexPart.abs z.im
  let inf : α := ComplexPart.inf
  -- An infinite part makes both parts infinite.
  let (x, y) := if x == inf || y == inf then (inf, inf) else (x, y)
  -- Otherwise a NaN part makes both parts NaN, and the result NaN.
  let (x, y) := if ComplexPart.isNaN x then (x, x) else if ComplexPart.isNaN y then (y, y) else (x, y)
  let l := if x < y then y else x
  let m := if x < y then x else y
  let r := if l == 0 || m == inf then 0 else m / l
  ComplexPart.sqrt (ComplexPart.fma r r 1) * l

/-- The text form `(1.000000+2.000000j)`, close to NumPy's `(1+2j)`. -/
instance [ToString α] : ToString (Complex α) where
  toString z :=
    let im := toString z.im
    "(" ++ toString z.re ++ (if im.startsWith "-" then "" else "+") ++ im ++ "j)"

end Complex

/-- The complex conjugation of entries, as NumPy's `conj`: the identity on the real types.
`isReal` says that `conj` is the identity, so that array functions can skip it. -/
class Conjugate (α : Type u) where
  /-- The conjugate of an entry. -/
  conj : α → α
  /-- Whether `conj` is the identity. -/
  isReal : Bool
  /-- On a real type, `conj` is the identity. -/
  conj_of_isReal : isReal = true → ∀ x, conj x = x

/-- The conjugation of a real type: the identity. -/
@[reducible] def Conjugate.ofReal (α : Type u) : Conjugate α := ⟨id, true, fun _ _ => rfl⟩

instance : Conjugate Bool := .ofReal Bool
instance : Conjugate Nat := .ofReal Nat
instance : Conjugate Int := .ofReal Int
instance : Conjugate Int8 := .ofReal Int8
instance : Conjugate Int16 := .ofReal Int16
instance : Conjugate Int32 := .ofReal Int32
instance : Conjugate Int64 := .ofReal Int64
instance : Conjugate UInt8 := .ofReal UInt8
instance : Conjugate UInt16 := .ofReal UInt16
instance : Conjugate UInt32 := .ofReal UInt32
instance : Conjugate UInt64 := .ofReal UInt64
instance : Conjugate Float32 := .ofReal Float32
instance : Conjugate Float := .ofReal Float

/-- The conjugation of complex numbers. -/
instance {α : Type u} [Neg α] : Conjugate (Complex α) := ⟨Complex.conj, false, fun h => nomatch h⟩

end Numeric
