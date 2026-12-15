/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.Scalar.Ops
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast

/-!
# Elementwise functions

The elementwise functions of the array API standard, on arrays of real numbers and booleans.

* Unary functions apply a scalar function to every entry: they are `map`s, and their specification
  `getElem_f` says that the entry at `j` is the scalar function applied to the entry of the argument
  at `j`.
* Binary functions broadcast their arguments, as the arithmetic operators do: they are `zipWith!`s,
  which panic if the shapes do not broadcast together. Their specification `getElem_f` gives the
  entry at `j` in terms of the entries at the broadcast indices `broadcastIndex a.shape j`, under
  the hypothesis that the shapes broadcast to `r`. The checked version of a binary function `f` with
  scalar function `g` is `zipWith? g`, specified by `zipWith?_eq` and `zipWith?_eq_none`.
* `NDArray.where` and `NDArray.clip` broadcast three arrays together, with `zipWith3!`.

The scalar functions come from the classes of `Numeric.Scalar.Ops`: `NumOps` (integers and floats),
`FloatOps` (floats), `BitOps` (integers and booleans) and `ShiftOps` (integers), and from the
functions `Scalar.maximum`, `Scalar.minimum`, `Scalar.sign` and `Scalar.clip`, which only compare.

Names follow the array API standard, in camel case: `floor_divide` is `floorDivide`, `bitwise_and`
is `bitwiseAnd`, `isnan` stays `isnan`. Addition, subtraction, multiplication and negation are the
operators `+`, `-`, `*` and unary `-` of `Numeric.NDArray.Broadcast`.
-/

public section

universe u v w x

namespace Numeric

/-! ### Broadcasting three shapes -/

theorem BroadcastCompat.trans {s t u : Shape} (h₁ : BroadcastCompat s t)
    (h₂ : BroadcastCompat t u) : BroadcastCompat s u := by
  induction s generalizing t u with
  | nil =>
    cases t with
    | nil => cases u with
      | nil => trivial
      | cons => simp at h₂
    | cons => simp at h₁
  | cons a s ih =>
    cases t with
    | nil => simp at h₁
    | cons b t =>
      cases u with
      | nil => simp at h₂
      | cons c u => exact ⟨by have := h₁.1; have := h₂.1; lia, ih h₁.2 h₂.2⟩

theorem BroadcastCompat.drop {s t : Shape} (h : BroadcastCompat s t) (k : Nat) :
    BroadcastCompat (s.drop k) (t.drop k) := by
  induction k generalizing s t with
  | zero => simpa
  | succ k ih =>
    cases s with
    | nil =>
      cases t with
      | nil => simp
      | cons => simp at h
    | cons a s =>
      cases t with
      | nil => simp at h
      | cons b t => simpa using ih h.2

theorem BroadcastsTo.trans {s t u : Shape} (h₁ : BroadcastsTo s t) (h₂ : BroadcastsTo t u) :
    BroadcastsTo s u := by
  obtain ⟨hl₁, hc₁⟩ := h₁
  obtain ⟨hl₂, hc₂⟩ := h₂
  refine ⟨by lia, ?_⟩
  have h := hc₂.drop (t.length - s.length)
  rw [List.drop_drop] at h
  have e : u.length - t.length + (t.length - s.length) = u.length - s.length := by lia
  rw [e] at h
  exact hc₁.trans h

/-- The shape to which three arrays of shapes `s`, `t` and `u` broadcast, if there is one. -/
@[expose] def broadcastShapes3 (s t u : Shape) : Option Shape :=
  (broadcastShapes s t).bind fun r => broadcastShapes r u

theorem broadcastsTo_of_broadcastShapes3 {s t u r : Shape} (h : broadcastShapes3 s t u = some r) :
    BroadcastsTo s r ∧ BroadcastsTo t r ∧ BroadcastsTo u r := by
  unfold broadcastShapes3 at h
  cases hst : broadcastShapes s t with
  | none => simp [hst] at h
  | some r' =>
    simp only [hst, Option.bind_some] at h
    have h₁ := broadcastsTo_of_broadcastShapes hst
    have h₂ := broadcastsTo_of_broadcastShapes h
    exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.1, h₂.2⟩

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]
  [Storage δ]

/-! ### Combining three arrays -/

/-- Combines `a`, `b` and `c` entry by entry, after broadcasting them to their common shape `r`. -/
@[specialize] def zipWith3 (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) : NDArray δ :=
  ofFn r fun j hj =>
    f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).1 hj))
      (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.1 hj))
      (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.2 hj))

/-- Combines `a`, `b` and `c` entry by entry, after broadcasting them to their common shape, or
returns `none` if their shapes do not broadcast together. -/
@[specialize] def zipWith3? (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ) :
    Option (NDArray δ) :=
  match h : broadcastShapes3 a.shape b.shape c.shape with
  | some r => some (zipWith3 f a b c r h)
  | none => none

/-- Combines `a`, `b` and `c` entry by entry, after broadcasting them to their common shape. Panics
if their shapes do not broadcast together. -/
@[specialize] def zipWith3! (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ) :
    NDArray δ :=
  match h : broadcastShapes3 a.shape b.shape c.shape with
  | some r => zipWith3 f a b c r h
  | none => panic! s!"shapes {a.shape}, {b.shape} and {c.shape} do not broadcast together"

/-! ### Identity -/

/-- The array API's `positive`: the array itself. -/
def positive (a : NDArray α) : NDArray α := a

/-! ### Unary functions -/

section

variable [NumOps α]

/-- The absolute value of each entry. On signed integers, the absolute value of the smallest
integer is itself, as in NumPy. -/
@[inline] def abs (a : NDArray α) : NDArray α := a.map NumOps.abs

/-- The floor of each entry: the largest integer `≤ x`. The identity on integer arrays. -/
@[inline] def floor (a : NDArray α) : NDArray α := a.map NumOps.floor

/-- The ceiling of each entry: the smallest integer `≥ x`. The identity on integer arrays. -/
@[inline] def ceil (a : NDArray α) : NDArray α := a.map NumOps.ceil

/-- Each entry rounded towards zero. The identity on integer arrays. -/
@[inline] def trunc (a : NDArray α) : NDArray α := a.map NumOps.trunc

/-- Each entry rounded to the nearest integer, half to even, as NumPy's `round` with
`decimals = 0`. The identity on integer arrays. -/
@[inline] def round (a : NDArray α) : NDArray α := a.map NumOps.round

/-- Whether each entry is NaN. -/
@[inline] def isnan (a : NDArray α) : NDArray Bool := a.map NumOps.isnan

/-- Whether each entry is infinite. -/
@[inline] def isinf (a : NDArray α) : NDArray Bool := a.map NumOps.isinf

/-- Whether each entry is finite: neither infinite nor NaN. -/
@[inline] def isfinite (a : NDArray α) : NDArray Bool := a.map NumOps.isfinite

end

section

variable [Mul α]

/-- The square of each entry: `x * x`. -/
@[inline] def square (a : NDArray α) : NDArray α := a.map (fun x => x * x)

end

section

variable [One α] [Div α]

/-- The reciprocal of each entry: `1 / x`. Meant for floating-point arrays: on integers, NumPy's
`reciprocal` is integer division with its own value at `0`. -/
@[inline] def reciprocal (a : NDArray α) : NDArray α := a.map (fun x => 1 / x)

end

section

variable [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] [Neg α]

/-- The sign of each entry: `1`, `-1`, `0` (for both zeros) or NaN (`Scalar.sign`). -/
@[inline] def sign (a : NDArray α) : NDArray α := a.map Scalar.sign

end

section

variable [FloatOps α]

/-- Whether the sign bit of each entry is set (true for `-0.0`). Lean has a single NaN, whose sign
bit is clear; NumPy also has NaNs with the sign bit set. -/
@[inline] def signbit (a : NDArray α) : NDArray Bool := a.map FloatOps.signbit

/-- The square root of each entry. -/
@[inline] def sqrt (a : NDArray α) : NDArray α := a.map FloatOps.sqrt

/-- The exponential of each entry. -/
@[inline] def exp (a : NDArray α) : NDArray α := a.map FloatOps.exp

/-- `exp x - 1` for each entry `x`, accurate near `0`. -/
@[inline] def expm1 (a : NDArray α) : NDArray α := a.map FloatOps.expm1

/-- The natural logarithm of each entry. -/
@[inline] def log (a : NDArray α) : NDArray α := a.map FloatOps.log

/-- `log (1 + x)` for each entry `x`, accurate near `0`. -/
@[inline] def log1p (a : NDArray α) : NDArray α := a.map FloatOps.log1p

/-- The base-2 logarithm of each entry. -/
@[inline] def log2 (a : NDArray α) : NDArray α := a.map FloatOps.log2

/-- The base-10 logarithm of each entry. -/
@[inline] def log10 (a : NDArray α) : NDArray α := a.map FloatOps.log10

/-- The sine of each entry. -/
@[inline] def sin (a : NDArray α) : NDArray α := a.map FloatOps.sin

/-- The cosine of each entry. -/
@[inline] def cos (a : NDArray α) : NDArray α := a.map FloatOps.cos

/-- The tangent of each entry. -/
@[inline] def tan (a : NDArray α) : NDArray α := a.map FloatOps.tan

/-- The inverse sine of each entry (NumPy's `arcsin`). -/
@[inline] def asin (a : NDArray α) : NDArray α := a.map FloatOps.asin

/-- The inverse cosine of each entry (NumPy's `arccos`). -/
@[inline] def acos (a : NDArray α) : NDArray α := a.map FloatOps.acos

/-- The inverse tangent of each entry (NumPy's `arctan`). -/
@[inline] def atan (a : NDArray α) : NDArray α := a.map FloatOps.atan

/-- The hyperbolic sine of each entry. -/
@[inline] def sinh (a : NDArray α) : NDArray α := a.map FloatOps.sinh

/-- The hyperbolic cosine of each entry. -/
@[inline] def cosh (a : NDArray α) : NDArray α := a.map FloatOps.cosh

/-- The hyperbolic tangent of each entry. -/
@[inline] def tanh (a : NDArray α) : NDArray α := a.map FloatOps.tanh

/-- The inverse hyperbolic sine of each entry (NumPy's `arcsinh`). -/
@[inline] def asinh (a : NDArray α) : NDArray α := a.map FloatOps.asinh

/-- The inverse hyperbolic cosine of each entry (NumPy's `arccosh`). -/
@[inline] def acosh (a : NDArray α) : NDArray α := a.map FloatOps.acosh

/-- The inverse hyperbolic tangent of each entry (NumPy's `arctanh`). -/
@[inline] def atanh (a : NDArray α) : NDArray α := a.map FloatOps.atanh

end

section

variable [BitOps α]

/-- The bitwise not of each entry (NumPy's `invert`); the logical not on boolean arrays. -/
@[inline] def bitwiseInvert (a : NDArray α) : NDArray α := a.map BitOps.bitwiseInvert

end

/-! ### Binary functions -/

section

variable [Div α]

/-- Entrywise division, with broadcasting: `a / b`. NumPy's `divide` converts integer arrays to
`float64` first; on integer types, `/` here is Lean's division. -/
@[inline] def divide (a b : NDArray α) : NDArray α := zipWith! (fun x y => x / y) a b

end

section

variable [NumOps α]

/-- Python's `//` entrywise, with broadcasting: the floor of the quotient. On integers, `0` when
the divisor is `0`, as in NumPy. -/
@[inline] def floorDivide (a b : NDArray α) : NDArray α := zipWith! NumOps.floorDivide a b

/-- Python's `%` entrywise, with broadcasting: the remainder has the sign of the divisor. On
integers, `0` when the divisor is `0`, as in NumPy. -/
@[inline] def remainder (a b : NDArray α) : NDArray α := zipWith! NumOps.remainder a b

/-- Entrywise power, with broadcasting (NumPy's `power`). On integers the power wraps around;
NumPy rejects negative integer exponents. -/
@[inline] def pow (a b : NDArray α) : NDArray α := zipWith! NumOps.pow a b

end

section

variable [LT α] [DecidableLT α] [BEq α]

/-- The entrywise maximum, with broadcasting. NaNs propagate (`Scalar.maximum`). -/
@[inline] def maximum (a b : NDArray α) : NDArray α := zipWith! Scalar.maximum a b

/-- The entrywise minimum, with broadcasting. NaNs propagate (`Scalar.minimum`). -/
@[inline] def minimum (a b : NDArray α) : NDArray α := zipWith! Scalar.minimum a b

end

section

variable [FloatOps α]

/-- `atan2 y x` entrywise, with broadcasting (NumPy's `arctan2`). -/
@[inline] def atan2 (a b : NDArray α) : NDArray α := zipWith! FloatOps.atan2 a b

/-- `sqrt (x ^ 2 + y ^ 2)` entrywise, with broadcasting. -/
@[inline] def hypot (a b : NDArray α) : NDArray α := zipWith! FloatOps.hypot a b

/-- The entries of `a` with the signs of the entries of `b`, with broadcasting. Lean has a single
NaN, whose sign bit is clear; NumPy also has NaNs with the sign bit set. -/
@[inline] def copysign (a b : NDArray α) : NDArray α := zipWith! FloatOps.copysign a b

/-- The floating-point number next to each entry of `a` towards the entry of `b`, with
broadcasting. -/
@[inline] def nextafter (a b : NDArray α) : NDArray α := zipWith! FloatOps.nextafter a b

/-- `log (exp x + exp y)` entrywise, with broadcasting. -/
@[inline] def logaddexp (a b : NDArray α) : NDArray α := zipWith! FloatOps.logaddexp a b

end

section

variable [BEq α]

/-- Entrywise `==`, with broadcasting. On floats, NaN is not equal to itself and `-0.0 == 0.0`. -/
@[inline] def equal (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => x == y) a b

/-- Entrywise `!=`, with broadcasting. -/
@[inline] def notEqual (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => x != y) a b

end

section

variable [LT α] [DecidableLT α]

/-- Entrywise `<`, with broadcasting. -/
@[inline] def less (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x < y)) a b

/-- Entrywise `>`, with broadcasting. -/
@[inline] def greater (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x > y)) a b

end

section

variable [LE α] [DecidableLE α]

/-- Entrywise `≤`, with broadcasting. -/
@[inline] def lessEqual (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x ≤ y)) a b

/-- Entrywise `≥`, with broadcasting. -/
@[inline] def greaterEqual (a b : NDArray α) : NDArray Bool :=
  zipWith! (fun x y => decide (x ≥ y)) a b

end

section

variable [BitOps α]

/-- Entrywise bitwise and, with broadcasting; the logical and on boolean arrays. -/
@[inline] def bitwiseAnd (a b : NDArray α) : NDArray α := zipWith! BitOps.bitwiseAnd a b

/-- Entrywise bitwise or, with broadcasting; the logical or on boolean arrays. -/
@[inline] def bitwiseOr (a b : NDArray α) : NDArray α := zipWith! BitOps.bitwiseOr a b

/-- Entrywise bitwise exclusive or, with broadcasting; the logical exclusive or on boolean
arrays. -/
@[inline] def bitwiseXor (a b : NDArray α) : NDArray α := zipWith! BitOps.bitwiseXor a b

end

section

variable [ShiftOps α]

/-- Entrywise left shift, with broadcasting (NumPy's `left_shift`): `0` when the shift is
negative or at least the number of bits. -/
@[inline] def bitwiseLeftShift (a b : NDArray α) : NDArray α := zipWith! ShiftOps.leftShift a b

/-- Entrywise right shift, with broadcasting (NumPy's `right_shift`), arithmetic on signed
types. -/
@[inline] def bitwiseRightShift (a b : NDArray α) : NDArray α := zipWith! ShiftOps.rightShift a b

end

/-! ### Logical functions -/

/-- The logical not of each entry. -/
@[inline] def logicalNot (a : NDArray Bool) : NDArray Bool := a.map (fun x => !x)

/-- Entrywise logical and, with broadcasting. -/
@[inline] def logicalAnd (a b : NDArray Bool) : NDArray Bool := zipWith! (fun x y => x && y) a b

/-- Entrywise logical or, with broadcasting. -/
@[inline] def logicalOr (a b : NDArray Bool) : NDArray Bool := zipWith! (fun x y => x || y) a b

/-- Entrywise logical exclusive or, with broadcasting. -/
@[inline] def logicalXor (a b : NDArray Bool) : NDArray Bool := zipWith! xor a b

/-! ### Selecting and clipping -/

/-- NumPy's `where`: the entry of `x` where `c` is true and the entry of `y` elsewhere, after
broadcasting the three arrays to their common shape. Panics if they do not broadcast together. -/
@[inline] def «where» (c : NDArray Bool) (x y : NDArray α) : NDArray α :=
  zipWith3! (fun c x y => if c then x else y) c x y

section

variable [LE α] [DecidableLE α] [BEq α]

/-- The array API's `clip`: each entry of `x` clipped to the interval from the entry of `lo` to the
entry of `hi`, after broadcasting the three arrays to their common shape (`Scalar.clip`). Panics if
they do not broadcast together.

NaNs propagate. When `x` equals a bound, the result is `x`: `clip (-0.0) 0.0 1.0` is `-0.0`. This
is what the array API specifies, and what NumPy computes when the bounds are scalars; when the
bounds are arrays, NumPy's `clip` returns the bound instead, which differs on signed zeros. -/
@[inline] def clip (x lo hi : NDArray α) : NDArray α := zipWith3! Scalar.clip x lo hi

end

end NDArray

end Numeric
