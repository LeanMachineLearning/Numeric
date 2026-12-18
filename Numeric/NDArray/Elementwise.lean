/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.Scalar.Ops
public import Numeric.Scalar.Complex
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast

/-!
# Elementwise functions

The elementwise functions of the array API standard, on arrays of real numbers and booleans, and on
arrays of complex numbers.

* Unary functions apply a scalar function to every entry: they are `map`s, and their specification
  `getElem_f` says that the entry at `j` is the scalar function applied to the entry of the argument
  at `j`.
* Binary functions broadcast their arguments, as the arithmetic operators do: they are `zipWith!`s,
  which panic if the shapes do not broadcast together. Their specification `getElem_f` gives the
  entry at `j` in terms of the entries at the broadcast indices `broadcastIndex a.shape j`, under
  the hypothesis that the shapes broadcast to `r`. The checked version of a binary function `f` with
  scalar function `g` is `zipWith? g`, specified by `zipWith?_eq` and `zipWith?_eq_none`.
* `NDArray.where` and `NDArray.clip` broadcast three arrays together, with `zipWith3!`.
  `zipWith3` is a specification, an `ofFn` over `broadcastIndex`; its code is `zipWith3Impl`
  (`zipWith3_eq_zipWith3Impl`), row by row with `zipWith3Rows`.

The functions of this file are compositions of the specifications `map`, `mapSame`, `zipWith`,
`zipWithSame` and `zipWith3`, exposed so that the kernel evaluates them.

The scalar functions come from the classes of `Numeric.Scalar.Ops`: `NumOps` (integers and floats),
`FloatOps` (floats), `BitOps` (integers and booleans) and `ShiftOps` (integers), and from the
functions `Scalar.maximum`, `Scalar.minimum`, `Scalar.sign` and `Scalar.clip`, which only compare.

On arrays of complex numbers (`NDArray (Complex α)` with `Complex64` or `Complex128` entries), the
functions are those of `Numeric.Scalar.Complex`, which follow NumPy's (and the C library's)
computations: bit for bit for most functions, within a few units in the last place for the others,
as that file details. They carry the C names of the complex functions: `cexp`, `clog`, `csqrt`,
`csin`, …, `cpow`, and `cisnan`, `csign`, `creciprocal`, `cround`, `cmaximum`, …. `real`, `imag` and
`conj` give the parts and the conjugate. `square`, `equal`, `notEqual`, `less`, … and the arithmetic
operators apply to complex arrays as they are, through the instances on `Complex α`.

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

/-- The positions of the first entries of a row of `zipWith3Rows` in the buffers of its arguments,
with the bounds of the positions of the row's entries. -/
abbrev RowTriple (a : NDArray α) (b : NDArray β) (c : NDArray γ) (n sa sb sc : Nat) :=
  {p : Nat × Nat × Nat // ∀ l < n, bcastPos p.1 sa l < Storage.size a.buf ∧
    bcastPos p.2.1 sb l < Storage.size b.buf ∧ bcastPos p.2.2 sc l < Storage.size c.buf}

/-- Combines `a`, `b` and `c` entry by entry after broadcasting them to the shape `r ≠ []`, row by
row, without materializing the broadcast arrays. -/
@[specialize] def zipWith3Rows (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r)
    (hc : BroadcastsTo c.shape r) (hr : r ≠ []) : NDArray δ :=
  let sa := bcastStep a.shape r
  let sb := bcastStep b.shape r
  let sc := bcastStep c.shape r
  let rd := r.dropLast
  let sta := bcastRowStrides a.shape r
  let stb := bcastRowStrides b.shape r
  let stc := bcastRowStrides c.shape r
  { shape := r
    buf := Storage.ofFn2 (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨(rowBase rd sta q, rowBase rd stb q, rowBase rd stc q),
        fun _ hl => ⟨a.size_buf ▸ bcastPos_lt ha hr hq hl, b.size_buf ▸ bcastPos_lt hb hr hq hl,
          c.size_buf ▸ bcastPos_lt hc hr hq hl⟩⟩ : RowTriple a b c (r.getLast hr) sa sb sc))
      (fun p l hl => f (Storage.get a.buf (bcastPos p.1.1 sa l) (p.2 l hl).1)
        (Storage.get b.buf (bcastPos p.1.2.1 sb l) (p.2 l hl).2.1)
        (Storage.get c.buf (bcastPos p.1.2.2 sc l) (p.2 l hl).2.2))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_eq_size_dropLast_mul hr] }

@[simp] theorem shape_zipWith3Rows (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r)
    (hc : BroadcastsTo c.shape r) (hr : r ≠ []) : (zipWith3Rows f a b c r ha hb hc hr).shape = r := by
  rfl

theorem getElem_zipWith3Rows (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r)
    (hc : BroadcastsTo c.shape r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWith3Rows f a b c r ha hb hc hr).shape) :
    (zipWith3Rows f a b c r ha hb hc hr)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex ha (by simpa using hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex hb (by simpa using hj)))
        (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex hc (by simpa using hj))) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b),
    getElem_eq_toArray (a := c)]
  simp only [toArray, zipWith3Rows, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · exact getElem_congr_idx (bcastPos_flatIndex ha.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hb.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hc.1 hr hj')

/-- `zipWith3` through `ofFn`, used by `zipWith3Impl` for 0-dimensional results. -/
@[specialize] def zipWith3Gen (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) : NDArray δ :=
  ofFn r fun j hj =>
    f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).1 hj))
      (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.1 hj))
      (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.2 hj))

/-- Combines `a`, `b` and `c` entry by entry, after broadcasting them to their common shape `r`:
the entry at `j` is `f` of the entries of `a`, `b` and `c` at their broadcast indices
`broadcastIndex _ j`. This is the specification; the code is `zipWith3Impl`
(`zipWith3_eq_zipWith3Impl`). -/
@[expose] noncomputable def zipWith3 (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    NDArray δ :=
  ofFn r fun j hj =>
    f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).1 hj))
      (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.1 hj))
      (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes3 h).2.2 hj))

/-- `zipWith3`, row by row (`zipWith3Rows`), or through `ofFn` for a 0-dimensional result. -/
@[specialize] def zipWith3Impl (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    NDArray δ :=
  if hr : r = [] then zipWith3Gen f a b c r h
  else zipWith3Rows f a b c r (broadcastsTo_of_broadcastShapes3 h).1
    (broadcastsTo_of_broadcastShapes3 h).2.1 (broadcastsTo_of_broadcastShapes3 h).2.2 hr

/-- The code of `zipWith3` computes `zipWith3`. -/
@[csimp] theorem zipWith3_eq_zipWith3Impl : @zipWith3 = @zipWith3Impl := by
  funext α β γ δ _ _ _ _ f a b c r h
  unfold zipWith3Impl
  split
  · rfl
  · apply NDArray.ext (by simp [zipWith3])
    intro j _ _
    rw [getElem_zipWith3Rows]
    simp only [zipWith3, getElem_ofFn]

/-- Combines `a`, `b` and `c` entry by entry, after broadcasting them to their common shape, or
returns `none` if their shapes do not broadcast together. -/
@[expose, specialize] def zipWith3? (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ) :
    Option (NDArray δ) :=
  match h : broadcastShapes3 a.shape b.shape c.shape with
  | some r => some (zipWith3 f a b c r h)
  | none => none

/-- Combines `a`, `b` and `c` entry by entry, after broadcasting them to their common shape. Panics
if their shapes do not broadcast together. -/
@[expose, specialize] def zipWith3! (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ) :
    NDArray δ :=
  match h : broadcastShapes3 a.shape b.shape c.shape with
  | some r => zipWith3 f a b c r h
  | none => panic! s!"shapes {a.shape}, {b.shape} and {c.shape} do not broadcast together"

/-! ### Identity -/

/-- The array API's `positive`: the array itself. -/
@[expose] def positive (a : NDArray α) : NDArray α := a

/-! ### Unary functions -/

section

variable [NumOps α]

/-- The absolute value of each entry. On signed integers, the absolute value of the smallest
integer is itself, as in NumPy. -/
@[expose, inline] def abs (a : NDArray α) : NDArray α := a.mapSame NumOps.abs

/-- The floor of each entry: the largest integer `≤ x`. The identity on integer arrays. -/
@[expose, inline] def floor (a : NDArray α) : NDArray α := a.mapSame NumOps.floor

/-- The ceiling of each entry: the smallest integer `≥ x`. The identity on integer arrays. -/
@[expose, inline] def ceil (a : NDArray α) : NDArray α := a.mapSame NumOps.ceil

/-- Each entry rounded towards zero. The identity on integer arrays. -/
@[expose, inline] def trunc (a : NDArray α) : NDArray α := a.mapSame NumOps.trunc

/-- Each entry rounded to the nearest integer, half to even, as NumPy's `round` with
`decimals = 0`. The identity on integer arrays. -/
@[expose, inline] def round (a : NDArray α) : NDArray α := a.mapSame NumOps.round

/-- Whether each entry is NaN. -/
@[expose, inline] def isnan (a : NDArray α) : NDArray Bool := a.map NumOps.isnan

/-- Whether each entry is infinite. -/
@[expose, inline] def isinf (a : NDArray α) : NDArray Bool := a.map NumOps.isinf

/-- Whether each entry is finite: neither infinite nor NaN. -/
@[expose, inline] def isfinite (a : NDArray α) : NDArray Bool := a.map NumOps.isfinite

end

section

variable [Mul α]

/-- The square of each entry: `x * x`. -/
@[expose, inline] def square (a : NDArray α) : NDArray α := a.mapSame (fun x => x * x)

end

section

variable [One α] [Div α]

/-- The reciprocal of each entry: `1 / x`. Meant for floating-point arrays: on integers, NumPy's
`reciprocal` is integer division with its own value at `0`. -/
@[expose, inline] def reciprocal (a : NDArray α) : NDArray α := a.mapSame (fun x => 1 / x)

end

section

variable [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] [Neg α]

/-- The sign of each entry: `1`, `-1`, `0` (for both zeros) or NaN (`Scalar.sign`). -/
@[expose, inline] def sign (a : NDArray α) : NDArray α := a.mapSame Scalar.sign

end

section

variable [FloatOps α]

/-- Whether the sign bit of each entry is set (true for `-0.0`). Lean has a single NaN, whose sign
bit is clear; NumPy also has NaNs with the sign bit set. -/
@[expose, inline] def signbit (a : NDArray α) : NDArray Bool := a.map FloatOps.signbit

/-- The square root of each entry. -/
@[expose, inline] def sqrt (a : NDArray α) : NDArray α := a.mapSame FloatOps.sqrt

/-- The exponential of each entry. -/
@[expose, inline] def exp (a : NDArray α) : NDArray α := a.mapSame FloatOps.exp

/-- `exp x - 1` for each entry `x`, accurate near `0`. -/
@[expose, inline] def expm1 (a : NDArray α) : NDArray α := a.mapSame FloatOps.expm1

/-- The natural logarithm of each entry. -/
@[expose, inline] def log (a : NDArray α) : NDArray α := a.mapSame FloatOps.log

/-- `log (1 + x)` for each entry `x`, accurate near `0`. -/
@[expose, inline] def log1p (a : NDArray α) : NDArray α := a.mapSame FloatOps.log1p

/-- The base-2 logarithm of each entry. -/
@[expose, inline] def log2 (a : NDArray α) : NDArray α := a.mapSame FloatOps.log2

/-- The base-10 logarithm of each entry. -/
@[expose, inline] def log10 (a : NDArray α) : NDArray α := a.mapSame FloatOps.log10

/-- The sine of each entry. -/
@[expose, inline] def sin (a : NDArray α) : NDArray α := a.mapSame FloatOps.sin

/-- The cosine of each entry. -/
@[expose, inline] def cos (a : NDArray α) : NDArray α := a.mapSame FloatOps.cos

/-- The tangent of each entry. -/
@[expose, inline] def tan (a : NDArray α) : NDArray α := a.mapSame FloatOps.tan

/-- The inverse sine of each entry (NumPy's `arcsin`). -/
@[expose, inline] def asin (a : NDArray α) : NDArray α := a.mapSame FloatOps.asin

/-- The inverse cosine of each entry (NumPy's `arccos`). -/
@[expose, inline] def acos (a : NDArray α) : NDArray α := a.mapSame FloatOps.acos

/-- The inverse tangent of each entry (NumPy's `arctan`). -/
@[expose, inline] def atan (a : NDArray α) : NDArray α := a.mapSame FloatOps.atan

/-- The hyperbolic sine of each entry. -/
@[expose, inline] def sinh (a : NDArray α) : NDArray α := a.mapSame FloatOps.sinh

/-- The hyperbolic cosine of each entry. -/
@[expose, inline] def cosh (a : NDArray α) : NDArray α := a.mapSame FloatOps.cosh

/-- The hyperbolic tangent of each entry. -/
@[expose, inline] def tanh (a : NDArray α) : NDArray α := a.mapSame FloatOps.tanh

/-- The inverse hyperbolic sine of each entry (NumPy's `arcsinh`). -/
@[expose, inline] def asinh (a : NDArray α) : NDArray α := a.mapSame FloatOps.asinh

/-- The inverse hyperbolic cosine of each entry (NumPy's `arccosh`). -/
@[expose, inline] def acosh (a : NDArray α) : NDArray α := a.mapSame FloatOps.acosh

/-- The inverse hyperbolic tangent of each entry (NumPy's `arctanh`). -/
@[expose, inline] def atanh (a : NDArray α) : NDArray α := a.mapSame FloatOps.atanh

end

section

variable [BitOps α]

/-- The bitwise not of each entry (NumPy's `invert`); the logical not on boolean arrays. -/
@[expose, inline] def bitwiseInvert (a : NDArray α) : NDArray α := a.mapSame BitOps.bitwiseInvert

end

/-! ### Binary functions -/

section

variable [Div α]

/-- Entrywise division, with broadcasting: `a / b`. NumPy's `divide` converts integer arrays to
`float64` first; on integer types, `/` here is Lean's division. -/
@[expose, inline] def divide (a b : NDArray α) : NDArray α := zipWithSame! (fun x y => x / y) a b

end

section

variable [NumOps α]

/-- Python's `//` entrywise, with broadcasting: the floor of the quotient. On integers, `0` when
the divisor is `0`, as in NumPy. -/
@[expose, inline] def floorDivide (a b : NDArray α) : NDArray α := zipWithSame! NumOps.floorDivide a b

/-- Python's `%` entrywise, with broadcasting: the remainder has the sign of the divisor. On
integers, `0` when the divisor is `0`, as in NumPy. -/
@[expose, inline] def remainder (a b : NDArray α) : NDArray α := zipWithSame! NumOps.remainder a b

/-- Entrywise power, with broadcasting (NumPy's `power`). On integers the power wraps around;
NumPy rejects negative integer exponents. -/
@[expose, inline] def pow (a b : NDArray α) : NDArray α := zipWithSame! NumOps.pow a b

end

section

variable [LT α] [DecidableLT α] [BEq α]

/-- The entrywise maximum, with broadcasting. NaNs propagate (`Scalar.maximum`). -/
@[expose, inline] def maximum (a b : NDArray α) : NDArray α := zipWithSame! Scalar.maximum a b

/-- The entrywise minimum, with broadcasting. NaNs propagate (`Scalar.minimum`). -/
@[expose, inline] def minimum (a b : NDArray α) : NDArray α := zipWithSame! Scalar.minimum a b

end

section

variable [FloatOps α]

/-- `atan2 y x` entrywise, with broadcasting (NumPy's `arctan2`). -/
@[expose, inline] def atan2 (a b : NDArray α) : NDArray α := zipWithSame! FloatOps.atan2 a b

/-- `sqrt (x ^ 2 + y ^ 2)` entrywise, with broadcasting. -/
@[expose, inline] def hypot (a b : NDArray α) : NDArray α := zipWithSame! FloatOps.hypot a b

/-- The entries of `a` with the signs of the entries of `b`, with broadcasting. Lean has a single
NaN, whose sign bit is clear; NumPy also has NaNs with the sign bit set. -/
@[expose, inline] def copysign (a b : NDArray α) : NDArray α := zipWithSame! FloatOps.copysign a b

/-- The floating-point number next to each entry of `a` towards the entry of `b`, with
broadcasting. -/
@[expose, inline] def nextafter (a b : NDArray α) : NDArray α := zipWithSame! FloatOps.nextafter a b

/-- `log (exp x + exp y)` entrywise, with broadcasting. -/
@[expose, inline] def logaddexp (a b : NDArray α) : NDArray α := zipWithSame! FloatOps.logaddexp a b

end

section

variable [BEq α]

/-- Entrywise `==`, with broadcasting. On floats, NaN is not equal to itself and `-0.0 == 0.0`. -/
@[expose, inline] def equal (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => x == y) a b

/-- Entrywise `!=`, with broadcasting. -/
@[expose, inline] def notEqual (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => x != y) a b

end

section

variable [LT α] [DecidableLT α]

/-- Entrywise `<`, with broadcasting. -/
@[expose, inline] def less (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x < y)) a b

/-- Entrywise `>`, with broadcasting. -/
@[expose, inline] def greater (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x > y)) a b

end

section

variable [LE α] [DecidableLE α]

/-- Entrywise `≤`, with broadcasting. -/
@[expose, inline] def lessEqual (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x ≤ y)) a b

/-- Entrywise `≥`, with broadcasting. -/
@[expose, inline] def greaterEqual (a b : NDArray α) : NDArray Bool :=
  zipWith! (fun x y => decide (x ≥ y)) a b

end

section

variable [BitOps α]

/-- Entrywise bitwise and, with broadcasting; the logical and on boolean arrays. -/
@[expose, inline] def bitwiseAnd (a b : NDArray α) : NDArray α := zipWithSame! BitOps.bitwiseAnd a b

/-- Entrywise bitwise or, with broadcasting; the logical or on boolean arrays. -/
@[expose, inline] def bitwiseOr (a b : NDArray α) : NDArray α := zipWithSame! BitOps.bitwiseOr a b

/-- Entrywise bitwise exclusive or, with broadcasting; the logical exclusive or on boolean
arrays. -/
@[expose, inline] def bitwiseXor (a b : NDArray α) : NDArray α := zipWithSame! BitOps.bitwiseXor a b

end

section

variable [ShiftOps α]

/-- Entrywise left shift, with broadcasting (NumPy's `left_shift`): `0` when the shift is
negative or at least the number of bits. -/
@[expose, inline] def bitwiseLeftShift (a b : NDArray α) : NDArray α := zipWithSame! ShiftOps.leftShift a b

/-- Entrywise right shift, with broadcasting (NumPy's `right_shift`), arithmetic on signed
types. -/
@[expose, inline] def bitwiseRightShift (a b : NDArray α) : NDArray α := zipWithSame! ShiftOps.rightShift a b

end

/-! ### Logical functions -/

/-- The logical not of each entry. -/
@[expose, inline] def logicalNot (a : NDArray Bool) : NDArray Bool := a.mapSame (fun x => !x)

/-- Entrywise logical and, with broadcasting. -/
@[expose, inline] def logicalAnd (a b : NDArray Bool) : NDArray Bool := zipWithSame! (fun x y => x && y) a b

/-- Entrywise logical or, with broadcasting. -/
@[expose, inline] def logicalOr (a b : NDArray Bool) : NDArray Bool := zipWithSame! (fun x y => x || y) a b

/-- Entrywise logical exclusive or, with broadcasting. -/
@[expose, inline] def logicalXor (a b : NDArray Bool) : NDArray Bool := zipWithSame! xor a b

/-! ### Complex arrays -/

section

variable {α : Type u} [Storage α]

/-- The real part of each entry: the array API's `real`, an array of the type of the parts
(`float32` for `complex64`, `float64` for `complex128`). -/
@[expose, inline] def real (a : NDArray (Complex α)) : NDArray α := a.map (·.re)

/-- The imaginary part of each entry: the array API's `imag`. -/
@[expose, inline] def imag (a : NDArray (Complex α)) : NDArray α := a.map (·.im)

/-- The complex conjugate of each entry: the array API's `conj`. The conjugate of `1 + 0i` is
`1 - 0i`, as in NumPy. -/
@[expose, inline] def conj [Neg α] (a : NDArray (Complex α)) : NDArray (Complex α) :=
  a.mapSame Complex.conj

end

section

variable {α : Type} [ComplexFloat α]

/-- Whether each entry has a NaN part: `isnan` on complex arrays (`Complex.isNaN`). -/
@[expose, inline] def cisnan (a : NDArray (Complex α)) : NDArray Bool := a.map Complex.isNaN

/-- Whether each entry has an infinite part: `isinf` on complex arrays (`Complex.isInf`). -/
@[expose, inline] def cisinf (a : NDArray (Complex α)) : NDArray Bool := a.map Complex.isInf

/-- Whether both parts of each entry are finite: `isfinite` on complex arrays
(`Complex.isFinite`). -/
@[expose, inline] def cisfinite (a : NDArray (Complex α)) : NDArray Bool := a.map Complex.isFinite

/-- Each part of each entry rounded to the nearest integer, half to even: `round` on complex arrays
(`Complex.rint`). -/
@[expose, inline] def cround (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.rint

/-- `z / |z|` for each entry `z`: `sign` on complex arrays, as NumPy (`Complex.sign`). -/
@[expose, inline] def csign (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.sign

/-- `1 / z` for each entry `z`: `reciprocal` on complex arrays, as NumPy's loop
(`Complex.reciprocal`). -/
@[expose, inline] def creciprocal (a : NDArray (Complex α)) : NDArray (Complex α) :=
  a.mapSame Complex.reciprocal

/-- The square root of each entry, principal branch: `sqrt` on complex arrays (`Complex.sqrt`, the C
library's `csqrt`). -/
@[expose, inline] def csqrt (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.sqrt

/-- The exponential of each entry: `exp` on complex arrays (`Complex.exp`, the C library's
`cexp`). -/
@[expose, inline] def cexp (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.exp

/-- `exp z - 1` for each entry `z`: `expm1` on complex arrays (`Complex.expm1`, NumPy's
formula). -/
@[expose, inline] def cexpm1 (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.expm1

/-- The principal logarithm of each entry: `log` on complex arrays (`Complex.log`, the C library's
`clog`). -/
@[expose, inline] def clog (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.log

/-- `log (1 + z)` for each entry `z`: `log1p` on complex arrays (`Complex.log1p`, NumPy's
formula). -/
@[expose, inline] def clog1p (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.log1p

/-- The base-2 logarithm of each entry: `log2` on complex arrays (`Complex.log2`). -/
@[expose, inline] def clog2 (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.log2

/-- The base-10 logarithm of each entry: `log10` on complex arrays (`Complex.log10`). -/
@[expose, inline] def clog10 (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.log10

/-- The sine of each entry: `sin` on complex arrays (`Complex.sin`, the C library's `csin`). -/
@[expose, inline] def csin (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.sin

/-- The cosine of each entry: `cos` on complex arrays (`Complex.cos`, the C library's `ccos`). -/
@[expose, inline] def ccos (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.cos

/-- The tangent of each entry: `tan` on complex arrays (`Complex.tan`, the C library's `ctan`). -/
@[expose, inline] def ctan (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.tan

/-- The hyperbolic sine of each entry: `sinh` on complex arrays (`Complex.sinh`, the C library's
`csinh`). -/
@[expose, inline] def csinh (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.sinh

/-- The hyperbolic cosine of each entry: `cosh` on complex arrays (`Complex.cosh`, the C library's
`ccosh`). -/
@[expose, inline] def ccosh (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.cosh

/-- The hyperbolic tangent of each entry: `tanh` on complex arrays (`Complex.tanh`, the C library's
`ctanh`). -/
@[expose, inline] def ctanh (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.tanh

/-- The inverse sine of each entry: `asin` on complex arrays (`Complex.asin`, the C library's
`casin`). -/
@[expose, inline] def casin (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.asin

/-- The inverse cosine of each entry: `acos` on complex arrays (`Complex.acos`, the C library's
`cacos`). -/
@[expose, inline] def cacos (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.acos

/-- The inverse tangent of each entry: `atan` on complex arrays (`Complex.atan`, the C library's
`catan`). -/
@[expose, inline] def catan (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.atan

/-- The inverse hyperbolic sine of each entry: `asinh` on complex arrays (`Complex.asinh`, the C
library's `casinh`). -/
@[expose, inline] def casinh (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.asinh

/-- The inverse hyperbolic cosine of each entry: `acosh` on complex arrays (`Complex.acosh`, the C
library's `cacosh`). -/
@[expose, inline] def cacosh (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.acosh

/-- The inverse hyperbolic tangent of each entry: `atanh` on complex arrays (`Complex.atanh`, the C
library's `catanh`). -/
@[expose, inline] def catanh (a : NDArray (Complex α)) : NDArray (Complex α) := a.mapSame Complex.atanh

/-- Entrywise power, with broadcasting: `pow` on complex arrays (`Complex.pow`, NumPy's
`npy_cpow`). Panics if the shapes do not broadcast together. -/
@[expose, inline] def cpow (a b : NDArray (Complex α)) : NDArray (Complex α) := zipWithSame! Complex.pow a b

/-- The entrywise maximum, with broadcasting, in NumPy's order on complex numbers
(`Complex.maximum`): NaNs propagate, and on ties the entry of `a` wins. Panics if the shapes do not
broadcast together. -/
@[expose, inline] def cmaximum (a b : NDArray (Complex α)) : NDArray (Complex α) :=
  zipWithSame! Complex.maximum a b

/-- The entrywise minimum, with broadcasting, in NumPy's order on complex numbers
(`Complex.minimum`). Panics if the shapes do not broadcast together. -/
@[expose, inline] def cminimum (a b : NDArray (Complex α)) : NDArray (Complex α) :=
  zipWithSame! Complex.minimum a b

end

/-! ### Selecting and clipping -/

/-- NumPy's `where`: the entry of `x` where `c` is true and the entry of `y` elsewhere, after
broadcasting the three arrays to their common shape. Panics if they do not broadcast together. -/
@[expose, inline] def «where» (c : NDArray Bool) (x y : NDArray α) : NDArray α :=
  zipWith3! (fun c x y => if c then x else y) c x y

section

variable [LE α] [DecidableLE α] [BEq α]

/-- The array API's `clip`: each entry of `x` clipped to the interval from the entry of `lo` to the
entry of `hi`, after broadcasting the three arrays to their common shape (`Scalar.clip`). Panics if
they do not broadcast together.

NaNs propagate. When `x` equals a bound, the result is `x`: `clip (-0.0) 0.0 1.0` is `-0.0`. This
is what the array API specifies, and what NumPy computes when the bounds are scalars; when the
bounds are arrays, NumPy's `clip` returns the bound instead, which differs on signed zeros. -/
@[expose, inline] def clip (x lo hi : NDArray α) : NDArray α := zipWith3! Scalar.clip x lo hi

end

end NDArray

end Numeric
