/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Scalar.Ops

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

@[expose] public section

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
def broadcastShapes3 (s t u : Shape) : Option Shape :=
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

theorem broadcastShapes3_of_eq {s t u : Shape} (h₁ : s = u) (h₂ : t = u) :
    broadcastShapes3 s t u = some u := by
  simp [broadcastShapes3, h₁, h₂, broadcastShapes_self]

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

@[simp] theorem shape_zipWith3 (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    (zipWith3 f a b c r h).shape = r := rfl

@[simp] theorem getElem_zipWith3 (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r)
    (j : List Nat) (hj : InBounds j (zipWith3 f a b c r h).shape) :
    (zipWith3 f a b c r h)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).1 hj))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.1 hj))
        (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.2 hj)) :=
  getElem_ofFn _ _ j hj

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

theorem zipWith3!_eq (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    {r : Shape} (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    zipWith3! f a b c = zipWith3 f a b c r h := by
  unfold zipWith3!
  split
  · rename_i r' h'
    have : r' = r := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem zipWith3?_eq (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    {r : Shape} (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    zipWith3? f a b c = some (zipWith3 f a b c r h) := by
  unfold zipWith3?
  split
  · rename_i r' h'
    have : r' = r := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem zipWith3?_eq_none (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    (h : broadcastShapes3 a.shape b.shape c.shape = none) : zipWith3? f a b c = none := by
  unfold zipWith3?
  split
  · rename_i r' h'
    rw [h] at h'
    cases h'
  · rfl

theorem shape_zipWith3! (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    {r : Shape} (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    (zipWith3! f a b c).shape = r := by
  rw [zipWith3!_eq f a b c h, shape_zipWith3]

theorem getElem_zipWith3! (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    {r : Shape} (h : broadcastShapes3 a.shape b.shape c.shape = some r) (j : List Nat)
    (hj : InBounds j (zipWith3! f a b c).shape) :
    (zipWith3! f a b c)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes3 h).1
          (shape_zipWith3! f a b c h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.1 (shape_zipWith3! f a b c h ▸ hj)))
        (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.2 (shape_zipWith3! f a b c h ▸ hj))) := by
  rw [getElem_of_eq (zipWith3!_eq f a b c h), getElem_zipWith3]

/-! ### Identity -/

/-- The array API's `positive`: the array itself. -/
def positive (a : NDArray α) : NDArray α := a

@[simp] theorem positive_eq (a : NDArray α) : positive a = a := rfl

@[simp] theorem shape_positive (a : NDArray α) : (positive a).shape = a.shape := rfl

@[simp] theorem getElem_positive (a : NDArray α) (j : List Nat)
    (hj : InBounds j (positive a).shape) : (positive a)[j] = a[j]'hj := rfl

/-! ### Unary functions -/

section

variable [NumOps α]

/-- The absolute value of each entry. On signed integers, the absolute value of the smallest
integer is itself, as in NumPy. -/
@[inline] def abs (a : NDArray α) : NDArray α := a.map NumOps.abs

@[simp] theorem shape_abs (a : NDArray α) : (abs a).shape = a.shape := rfl

@[simp] theorem getElem_abs (a : NDArray α) (j : List Nat) (hj : InBounds j (abs a).shape) :
    (abs a)[j] = NumOps.abs (a[j]'hj) :=
  getElem_map _ a j hj

/-- The floor of each entry: the largest integer `≤ x`. The identity on integer arrays. -/
@[inline] def floor (a : NDArray α) : NDArray α := a.map NumOps.floor

@[simp] theorem shape_floor (a : NDArray α) : (floor a).shape = a.shape := rfl

@[simp] theorem getElem_floor (a : NDArray α) (j : List Nat) (hj : InBounds j (floor a).shape) :
    (floor a)[j] = NumOps.floor (a[j]'hj) :=
  getElem_map _ a j hj

/-- The ceiling of each entry: the smallest integer `≥ x`. The identity on integer arrays. -/
@[inline] def ceil (a : NDArray α) : NDArray α := a.map NumOps.ceil

@[simp] theorem shape_ceil (a : NDArray α) : (ceil a).shape = a.shape := rfl

@[simp] theorem getElem_ceil (a : NDArray α) (j : List Nat) (hj : InBounds j (ceil a).shape) :
    (ceil a)[j] = NumOps.ceil (a[j]'hj) :=
  getElem_map _ a j hj

/-- Each entry rounded towards zero. The identity on integer arrays. -/
@[inline] def trunc (a : NDArray α) : NDArray α := a.map NumOps.trunc

@[simp] theorem shape_trunc (a : NDArray α) : (trunc a).shape = a.shape := rfl

@[simp] theorem getElem_trunc (a : NDArray α) (j : List Nat) (hj : InBounds j (trunc a).shape) :
    (trunc a)[j] = NumOps.trunc (a[j]'hj) :=
  getElem_map _ a j hj

/-- Each entry rounded to the nearest integer, half to even, as NumPy's `round` with
`decimals = 0`. The identity on integer arrays. -/
@[inline] def round (a : NDArray α) : NDArray α := a.map NumOps.round

@[simp] theorem shape_round (a : NDArray α) : (round a).shape = a.shape := rfl

@[simp] theorem getElem_round (a : NDArray α) (j : List Nat) (hj : InBounds j (round a).shape) :
    (round a)[j] = NumOps.round (a[j]'hj) :=
  getElem_map _ a j hj

/-- Whether each entry is NaN. -/
@[inline] def isnan (a : NDArray α) : NDArray Bool := a.map NumOps.isnan

@[simp] theorem shape_isnan (a : NDArray α) : (isnan a).shape = a.shape := rfl

@[simp] theorem getElem_isnan (a : NDArray α) (j : List Nat) (hj : InBounds j (isnan a).shape) :
    (isnan a)[j] = NumOps.isnan (a[j]'hj) :=
  getElem_map _ a j hj

/-- Whether each entry is infinite. -/
@[inline] def isinf (a : NDArray α) : NDArray Bool := a.map NumOps.isinf

@[simp] theorem shape_isinf (a : NDArray α) : (isinf a).shape = a.shape := rfl

@[simp] theorem getElem_isinf (a : NDArray α) (j : List Nat) (hj : InBounds j (isinf a).shape) :
    (isinf a)[j] = NumOps.isinf (a[j]'hj) :=
  getElem_map _ a j hj

/-- Whether each entry is finite: neither infinite nor NaN. -/
@[inline] def isfinite (a : NDArray α) : NDArray Bool := a.map NumOps.isfinite

@[simp] theorem shape_isfinite (a : NDArray α) : (isfinite a).shape = a.shape := rfl

@[simp] theorem getElem_isfinite (a : NDArray α) (j : List Nat)
    (hj : InBounds j (isfinite a).shape) :
    (isfinite a)[j] = NumOps.isfinite (a[j]'hj) :=
  getElem_map _ a j hj

end

section

variable [Mul α]

/-- The square of each entry: `x * x`. -/
@[inline] def square (a : NDArray α) : NDArray α := a.map (fun x => x * x)

@[simp] theorem shape_square (a : NDArray α) : (square a).shape = a.shape := rfl

@[simp] theorem getElem_square (a : NDArray α) (j : List Nat) (hj : InBounds j (square a).shape) :
    (square a)[j] = (a[j]'hj) * (a[j]'hj) :=
  getElem_map _ a j hj

end

section

variable [One α] [Div α]

/-- The reciprocal of each entry: `1 / x`. Meant for floating-point arrays: on integers, NumPy's
`reciprocal` is integer division with its own value at `0`. -/
@[inline] def reciprocal (a : NDArray α) : NDArray α := a.map (fun x => 1 / x)

@[simp] theorem shape_reciprocal (a : NDArray α) : (reciprocal a).shape = a.shape := rfl

@[simp] theorem getElem_reciprocal (a : NDArray α) (j : List Nat)
    (hj : InBounds j (reciprocal a).shape) :
    (reciprocal a)[j] = 1 / (a[j]'hj) :=
  getElem_map _ a j hj

end

section

variable [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] [Neg α]

/-- The sign of each entry: `1`, `-1`, `0` (for both zeros) or NaN (`Scalar.sign`). -/
@[inline] def sign (a : NDArray α) : NDArray α := a.map Scalar.sign

@[simp] theorem shape_sign (a : NDArray α) : (sign a).shape = a.shape := rfl

@[simp] theorem getElem_sign (a : NDArray α) (j : List Nat) (hj : InBounds j (sign a).shape) :
    (sign a)[j] = Scalar.sign (a[j]'hj) :=
  getElem_map _ a j hj

end

section

variable [FloatOps α]

/-- Whether the sign bit of each entry is set (true for `-0.0`). Lean has a single NaN, whose sign
bit is clear; NumPy also has NaNs with the sign bit set. -/
@[inline] def signbit (a : NDArray α) : NDArray Bool := a.map FloatOps.signbit

@[simp] theorem shape_signbit (a : NDArray α) : (signbit a).shape = a.shape := rfl

@[simp] theorem getElem_signbit (a : NDArray α) (j : List Nat) (hj : InBounds j (signbit a).shape) :
    (signbit a)[j] = FloatOps.signbit (a[j]'hj) :=
  getElem_map _ a j hj

/-- The square root of each entry. -/
@[inline] def sqrt (a : NDArray α) : NDArray α := a.map FloatOps.sqrt

@[simp] theorem shape_sqrt (a : NDArray α) : (sqrt a).shape = a.shape := rfl

@[simp] theorem getElem_sqrt (a : NDArray α) (j : List Nat) (hj : InBounds j (sqrt a).shape) :
    (sqrt a)[j] = FloatOps.sqrt (a[j]'hj) :=
  getElem_map _ a j hj

/-- The exponential of each entry. -/
@[inline] def exp (a : NDArray α) : NDArray α := a.map FloatOps.exp

@[simp] theorem shape_exp (a : NDArray α) : (exp a).shape = a.shape := rfl

@[simp] theorem getElem_exp (a : NDArray α) (j : List Nat) (hj : InBounds j (exp a).shape) :
    (exp a)[j] = FloatOps.exp (a[j]'hj) :=
  getElem_map _ a j hj

/-- `exp x - 1` for each entry `x`, accurate near `0`. -/
@[inline] def expm1 (a : NDArray α) : NDArray α := a.map FloatOps.expm1

@[simp] theorem shape_expm1 (a : NDArray α) : (expm1 a).shape = a.shape := rfl

@[simp] theorem getElem_expm1 (a : NDArray α) (j : List Nat) (hj : InBounds j (expm1 a).shape) :
    (expm1 a)[j] = FloatOps.expm1 (a[j]'hj) :=
  getElem_map _ a j hj

/-- The natural logarithm of each entry. -/
@[inline] def log (a : NDArray α) : NDArray α := a.map FloatOps.log

@[simp] theorem shape_log (a : NDArray α) : (log a).shape = a.shape := rfl

@[simp] theorem getElem_log (a : NDArray α) (j : List Nat) (hj : InBounds j (log a).shape) :
    (log a)[j] = FloatOps.log (a[j]'hj) :=
  getElem_map _ a j hj

/-- `log (1 + x)` for each entry `x`, accurate near `0`. -/
@[inline] def log1p (a : NDArray α) : NDArray α := a.map FloatOps.log1p

@[simp] theorem shape_log1p (a : NDArray α) : (log1p a).shape = a.shape := rfl

@[simp] theorem getElem_log1p (a : NDArray α) (j : List Nat) (hj : InBounds j (log1p a).shape) :
    (log1p a)[j] = FloatOps.log1p (a[j]'hj) :=
  getElem_map _ a j hj

/-- The base-2 logarithm of each entry. -/
@[inline] def log2 (a : NDArray α) : NDArray α := a.map FloatOps.log2

@[simp] theorem shape_log2 (a : NDArray α) : (log2 a).shape = a.shape := rfl

@[simp] theorem getElem_log2 (a : NDArray α) (j : List Nat) (hj : InBounds j (log2 a).shape) :
    (log2 a)[j] = FloatOps.log2 (a[j]'hj) :=
  getElem_map _ a j hj

/-- The base-10 logarithm of each entry. -/
@[inline] def log10 (a : NDArray α) : NDArray α := a.map FloatOps.log10

@[simp] theorem shape_log10 (a : NDArray α) : (log10 a).shape = a.shape := rfl

@[simp] theorem getElem_log10 (a : NDArray α) (j : List Nat) (hj : InBounds j (log10 a).shape) :
    (log10 a)[j] = FloatOps.log10 (a[j]'hj) :=
  getElem_map _ a j hj

/-- The sine of each entry. -/
@[inline] def sin (a : NDArray α) : NDArray α := a.map FloatOps.sin

@[simp] theorem shape_sin (a : NDArray α) : (sin a).shape = a.shape := rfl

@[simp] theorem getElem_sin (a : NDArray α) (j : List Nat) (hj : InBounds j (sin a).shape) :
    (sin a)[j] = FloatOps.sin (a[j]'hj) :=
  getElem_map _ a j hj

/-- The cosine of each entry. -/
@[inline] def cos (a : NDArray α) : NDArray α := a.map FloatOps.cos

@[simp] theorem shape_cos (a : NDArray α) : (cos a).shape = a.shape := rfl

@[simp] theorem getElem_cos (a : NDArray α) (j : List Nat) (hj : InBounds j (cos a).shape) :
    (cos a)[j] = FloatOps.cos (a[j]'hj) :=
  getElem_map _ a j hj

/-- The tangent of each entry. -/
@[inline] def tan (a : NDArray α) : NDArray α := a.map FloatOps.tan

@[simp] theorem shape_tan (a : NDArray α) : (tan a).shape = a.shape := rfl

@[simp] theorem getElem_tan (a : NDArray α) (j : List Nat) (hj : InBounds j (tan a).shape) :
    (tan a)[j] = FloatOps.tan (a[j]'hj) :=
  getElem_map _ a j hj

/-- The inverse sine of each entry (NumPy's `arcsin`). -/
@[inline] def asin (a : NDArray α) : NDArray α := a.map FloatOps.asin

@[simp] theorem shape_asin (a : NDArray α) : (asin a).shape = a.shape := rfl

@[simp] theorem getElem_asin (a : NDArray α) (j : List Nat) (hj : InBounds j (asin a).shape) :
    (asin a)[j] = FloatOps.asin (a[j]'hj) :=
  getElem_map _ a j hj

/-- The inverse cosine of each entry (NumPy's `arccos`). -/
@[inline] def acos (a : NDArray α) : NDArray α := a.map FloatOps.acos

@[simp] theorem shape_acos (a : NDArray α) : (acos a).shape = a.shape := rfl

@[simp] theorem getElem_acos (a : NDArray α) (j : List Nat) (hj : InBounds j (acos a).shape) :
    (acos a)[j] = FloatOps.acos (a[j]'hj) :=
  getElem_map _ a j hj

/-- The inverse tangent of each entry (NumPy's `arctan`). -/
@[inline] def atan (a : NDArray α) : NDArray α := a.map FloatOps.atan

@[simp] theorem shape_atan (a : NDArray α) : (atan a).shape = a.shape := rfl

@[simp] theorem getElem_atan (a : NDArray α) (j : List Nat) (hj : InBounds j (atan a).shape) :
    (atan a)[j] = FloatOps.atan (a[j]'hj) :=
  getElem_map _ a j hj

/-- The hyperbolic sine of each entry. -/
@[inline] def sinh (a : NDArray α) : NDArray α := a.map FloatOps.sinh

@[simp] theorem shape_sinh (a : NDArray α) : (sinh a).shape = a.shape := rfl

@[simp] theorem getElem_sinh (a : NDArray α) (j : List Nat) (hj : InBounds j (sinh a).shape) :
    (sinh a)[j] = FloatOps.sinh (a[j]'hj) :=
  getElem_map _ a j hj

/-- The hyperbolic cosine of each entry. -/
@[inline] def cosh (a : NDArray α) : NDArray α := a.map FloatOps.cosh

@[simp] theorem shape_cosh (a : NDArray α) : (cosh a).shape = a.shape := rfl

@[simp] theorem getElem_cosh (a : NDArray α) (j : List Nat) (hj : InBounds j (cosh a).shape) :
    (cosh a)[j] = FloatOps.cosh (a[j]'hj) :=
  getElem_map _ a j hj

/-- The hyperbolic tangent of each entry. -/
@[inline] def tanh (a : NDArray α) : NDArray α := a.map FloatOps.tanh

@[simp] theorem shape_tanh (a : NDArray α) : (tanh a).shape = a.shape := rfl

@[simp] theorem getElem_tanh (a : NDArray α) (j : List Nat) (hj : InBounds j (tanh a).shape) :
    (tanh a)[j] = FloatOps.tanh (a[j]'hj) :=
  getElem_map _ a j hj

/-- The inverse hyperbolic sine of each entry (NumPy's `arcsinh`). -/
@[inline] def asinh (a : NDArray α) : NDArray α := a.map FloatOps.asinh

@[simp] theorem shape_asinh (a : NDArray α) : (asinh a).shape = a.shape := rfl

@[simp] theorem getElem_asinh (a : NDArray α) (j : List Nat) (hj : InBounds j (asinh a).shape) :
    (asinh a)[j] = FloatOps.asinh (a[j]'hj) :=
  getElem_map _ a j hj

/-- The inverse hyperbolic cosine of each entry (NumPy's `arccosh`). -/
@[inline] def acosh (a : NDArray α) : NDArray α := a.map FloatOps.acosh

@[simp] theorem shape_acosh (a : NDArray α) : (acosh a).shape = a.shape := rfl

@[simp] theorem getElem_acosh (a : NDArray α) (j : List Nat) (hj : InBounds j (acosh a).shape) :
    (acosh a)[j] = FloatOps.acosh (a[j]'hj) :=
  getElem_map _ a j hj

/-- The inverse hyperbolic tangent of each entry (NumPy's `arctanh`). -/
@[inline] def atanh (a : NDArray α) : NDArray α := a.map FloatOps.atanh

@[simp] theorem shape_atanh (a : NDArray α) : (atanh a).shape = a.shape := rfl

@[simp] theorem getElem_atanh (a : NDArray α) (j : List Nat) (hj : InBounds j (atanh a).shape) :
    (atanh a)[j] = FloatOps.atanh (a[j]'hj) :=
  getElem_map _ a j hj

end

section

variable [BitOps α]

/-- The bitwise not of each entry (NumPy's `invert`); the logical not on boolean arrays. -/
@[inline] def bitwiseInvert (a : NDArray α) : NDArray α := a.map BitOps.bitwiseInvert

@[simp] theorem shape_bitwiseInvert (a : NDArray α) : (bitwiseInvert a).shape = a.shape := rfl

@[simp] theorem getElem_bitwiseInvert (a : NDArray α) (j : List Nat)
    (hj : InBounds j (bitwiseInvert a).shape) :
    (bitwiseInvert a)[j] = BitOps.bitwiseInvert (a[j]'hj) :=
  getElem_map _ a j hj

end

/-! ### Binary functions -/

section

variable [Div α]

/-- Entrywise division, with broadcasting: `a / b`. NumPy's `divide` converts integer arrays to
`float64` first; on integer types, `/` here is Lean's division. -/
@[inline] def divide (a b : NDArray α) : NDArray α := zipWith! (fun x y => x / y) a b

theorem shape_divide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (divide a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_divide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (divide a b).shape) :
    (divide a b)[j] =
      (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_divide h ▸ hj))) /
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_divide h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [NumOps α]

/-- Python's `//` entrywise, with broadcasting: the floor of the quotient. On integers, `0` when
the divisor is `0`, as in NumPy. -/
@[inline] def floorDivide (a b : NDArray α) : NDArray α := zipWith! NumOps.floorDivide a b

theorem shape_floorDivide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (floorDivide a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_floorDivide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (floorDivide a b).shape) :
    (floorDivide a b)[j] =
      NumOps.floorDivide
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_floorDivide h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_floorDivide h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Python's `%` entrywise, with broadcasting: the remainder has the sign of the divisor. On
integers, `0` when the divisor is `0`, as in NumPy. -/
@[inline] def remainder (a b : NDArray α) : NDArray α := zipWith! NumOps.remainder a b

theorem shape_remainder {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (remainder a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_remainder {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (remainder a b).shape) :
    (remainder a b)[j] =
      NumOps.remainder
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_remainder h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_remainder h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise power, with broadcasting (NumPy's `power`). On integers the power wraps around;
NumPy rejects negative integer exponents. -/
@[inline] def pow (a b : NDArray α) : NDArray α := zipWith! NumOps.pow a b

theorem shape_pow {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (pow a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_pow {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (pow a b).shape) :
    (pow a b)[j] =
      NumOps.pow
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_pow h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_pow h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [LT α] [DecidableLT α] [BEq α]

/-- The entrywise maximum, with broadcasting. NaNs propagate (`Scalar.maximum`). -/
@[inline] def maximum (a b : NDArray α) : NDArray α := zipWith! Scalar.maximum a b

theorem shape_maximum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (maximum a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_maximum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (maximum a b).shape) :
    (maximum a b)[j] =
      Scalar.maximum
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_maximum h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_maximum h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- The entrywise minimum, with broadcasting. NaNs propagate (`Scalar.minimum`). -/
@[inline] def minimum (a b : NDArray α) : NDArray α := zipWith! Scalar.minimum a b

theorem shape_minimum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (minimum a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_minimum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (minimum a b).shape) :
    (minimum a b)[j] =
      Scalar.minimum
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_minimum h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_minimum h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [FloatOps α]

/-- `atan2 y x` entrywise, with broadcasting (NumPy's `arctan2`). -/
@[inline] def atan2 (a b : NDArray α) : NDArray α := zipWith! FloatOps.atan2 a b

theorem shape_atan2 {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (atan2 a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_atan2 {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (atan2 a b).shape) :
    (atan2 a b)[j] =
      FloatOps.atan2
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_atan2 h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_atan2 h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- `sqrt (x ^ 2 + y ^ 2)` entrywise, with broadcasting. -/
@[inline] def hypot (a b : NDArray α) : NDArray α := zipWith! FloatOps.hypot a b

theorem shape_hypot {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (hypot a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_hypot {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (hypot a b).shape) :
    (hypot a b)[j] =
      FloatOps.hypot
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_hypot h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_hypot h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- The entries of `a` with the signs of the entries of `b`, with broadcasting. Lean has a single
NaN, whose sign bit is clear; NumPy also has NaNs with the sign bit set. -/
@[inline] def copysign (a b : NDArray α) : NDArray α := zipWith! FloatOps.copysign a b

theorem shape_copysign {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (copysign a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_copysign {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (copysign a b).shape) :
    (copysign a b)[j] =
      FloatOps.copysign
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_copysign h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_copysign h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- The floating-point number next to each entry of `a` towards the entry of `b`, with
broadcasting. -/
@[inline] def nextafter (a b : NDArray α) : NDArray α := zipWith! FloatOps.nextafter a b

theorem shape_nextafter {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (nextafter a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_nextafter {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (nextafter a b).shape) :
    (nextafter a b)[j] =
      FloatOps.nextafter
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_nextafter h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_nextafter h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- `log (exp x + exp y)` entrywise, with broadcasting. -/
@[inline] def logaddexp (a b : NDArray α) : NDArray α := zipWith! FloatOps.logaddexp a b

theorem shape_logaddexp {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logaddexp a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_logaddexp {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logaddexp a b).shape) :
    (logaddexp a b)[j] =
      FloatOps.logaddexp
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logaddexp h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logaddexp h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [BEq α]

/-- Entrywise `==`, with broadcasting. On floats, NaN is not equal to itself and `-0.0 == 0.0`. -/
@[inline] def equal (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => x == y) a b

theorem shape_equal {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (equal a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_equal {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (equal a b).shape) :
    (equal a b)[j] =
      ((a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_equal h ▸ hj))) ==
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_equal h ▸ hj)))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise `!=`, with broadcasting. -/
@[inline] def notEqual (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => x != y) a b

theorem shape_notEqual {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (notEqual a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_notEqual {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (notEqual a b).shape) :
    (notEqual a b)[j] =
      ((a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_notEqual h ▸ hj))) !=
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_notEqual h ▸ hj)))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [LT α] [DecidableLT α]

/-- Entrywise `<`, with broadcasting. -/
@[inline] def less (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x < y)) a b

theorem shape_less {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (less a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_less {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (less a b).shape) :
    (less a b)[j] = decide
      (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_less h ▸ hj)) <
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_less h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise `>`, with broadcasting. -/
@[inline] def greater (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x > y)) a b

theorem shape_greater {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (greater a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_greater {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (greater a b).shape) :
    (greater a b)[j] = decide
      (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_greater h ▸ hj)) >
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_greater h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [LE α] [DecidableLE α]

/-- Entrywise `≤`, with broadcasting. -/
@[inline] def lessEqual (a b : NDArray α) : NDArray Bool := zipWith! (fun x y => decide (x ≤ y)) a b

theorem shape_lessEqual {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (lessEqual a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_lessEqual {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (lessEqual a b).shape) :
    (lessEqual a b)[j] = decide
      (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_lessEqual h ▸ hj)) ≤
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_lessEqual h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise `≥`, with broadcasting. -/
@[inline] def greaterEqual (a b : NDArray α) : NDArray Bool :=
  zipWith! (fun x y => decide (x ≥ y)) a b

theorem shape_greaterEqual {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (greaterEqual a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_greaterEqual {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (greaterEqual a b).shape) :
    (greaterEqual a b)[j] = decide
      (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_greaterEqual h ▸ hj)) ≥
        b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_greaterEqual h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [BitOps α]

/-- Entrywise bitwise and, with broadcasting; the logical and on boolean arrays. -/
@[inline] def bitwiseAnd (a b : NDArray α) : NDArray α := zipWith! BitOps.bitwiseAnd a b

theorem shape_bitwiseAnd {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseAnd a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_bitwiseAnd {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseAnd a b).shape) :
    (bitwiseAnd a b)[j] =
      BitOps.bitwiseAnd
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseAnd h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseAnd h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise bitwise or, with broadcasting; the logical or on boolean arrays. -/
@[inline] def bitwiseOr (a b : NDArray α) : NDArray α := zipWith! BitOps.bitwiseOr a b

theorem shape_bitwiseOr {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseOr a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_bitwiseOr {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseOr a b).shape) :
    (bitwiseOr a b)[j] =
      BitOps.bitwiseOr
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseOr h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseOr h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise bitwise exclusive or, with broadcasting; the logical exclusive or on boolean
arrays. -/
@[inline] def bitwiseXor (a b : NDArray α) : NDArray α := zipWith! BitOps.bitwiseXor a b

theorem shape_bitwiseXor {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseXor a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_bitwiseXor {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseXor a b).shape) :
    (bitwiseXor a b)[j] =
      BitOps.bitwiseXor
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseXor h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseXor h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

section

variable [ShiftOps α]

/-- Entrywise left shift, with broadcasting (NumPy's `left_shift`): `0` when the shift is
negative or at least the number of bits. -/
@[inline] def bitwiseLeftShift (a b : NDArray α) : NDArray α := zipWith! ShiftOps.leftShift a b

theorem shape_bitwiseLeftShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseLeftShift a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_bitwiseLeftShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseLeftShift a b).shape) :
    (bitwiseLeftShift a b)[j] =
      ShiftOps.leftShift
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseLeftShift h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseLeftShift h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise right shift, with broadcasting (NumPy's `right_shift`), arithmetic on signed
types. -/
@[inline] def bitwiseRightShift (a b : NDArray α) : NDArray α := zipWith! ShiftOps.rightShift a b

theorem shape_bitwiseRightShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseRightShift a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_bitwiseRightShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseRightShift a b).shape) :
    (bitwiseRightShift a b)[j] =
      ShiftOps.rightShift
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseRightShift h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseRightShift h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

end

/-! ### Logical functions -/

/-- The logical not of each entry. -/
@[inline] def logicalNot (a : NDArray Bool) : NDArray Bool := a.map (fun x => !x)

@[simp] theorem shape_logicalNot (a : NDArray Bool) : (logicalNot a).shape = a.shape := rfl

@[simp] theorem getElem_logicalNot (a : NDArray Bool) (j : List Nat)
    (hj : InBounds j (logicalNot a).shape) :
    (logicalNot a)[j] = !(a[j]'hj) :=
  getElem_map _ a j hj

/-- Entrywise logical and, with broadcasting. -/
@[inline] def logicalAnd (a b : NDArray Bool) : NDArray Bool := zipWith! (fun x y => x && y) a b

theorem shape_logicalAnd {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logicalAnd a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_logicalAnd {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logicalAnd a b).shape) :
    (logicalAnd a b)[j] =
      ((a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logicalAnd h ▸ hj))) &&
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logicalAnd h ▸ hj)))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise logical or, with broadcasting. -/
@[inline] def logicalOr (a b : NDArray Bool) : NDArray Bool := zipWith! (fun x y => x || y) a b

theorem shape_logicalOr {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logicalOr a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_logicalOr {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logicalOr a b).shape) :
    (logicalOr a b)[j] =
      ((a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logicalOr h ▸ hj))) ||
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logicalOr h ▸ hj)))) :=
  getElem_zipWith! _ a b h j hj

/-- Entrywise logical exclusive or, with broadcasting. -/
@[inline] def logicalXor (a b : NDArray Bool) : NDArray Bool := zipWith! xor a b

theorem shape_logicalXor {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logicalXor a b).shape = r :=
  shape_zipWith! _ a b h

theorem getElem_logicalXor {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logicalXor a b).shape) :
    (logicalXor a b)[j] =
      xor
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logicalXor h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logicalXor h ▸ hj))) :=
  getElem_zipWith! _ a b h j hj

/-! ### Selecting and clipping -/

/-- NumPy's `where`: the entry of `x` where `c` is true and the entry of `y` elsewhere, after
broadcasting the three arrays to their common shape. Panics if they do not broadcast together. -/
@[inline] def «where» (c : NDArray Bool) (x y : NDArray α) : NDArray α :=
  zipWith3! (fun c x y => if c then x else y) c x y

theorem shape_where {c : NDArray Bool} {x y : NDArray α} {r : Shape}
    (h : broadcastShapes3 c.shape x.shape y.shape = some r) : (NDArray.where c x y).shape = r :=
  shape_zipWith3! _ c x y h

theorem getElem_where {c : NDArray Bool} {x y : NDArray α} {r : Shape}
    (h : broadcastShapes3 c.shape x.shape y.shape = some r) (j : List Nat)
    (hj : InBounds j (NDArray.where c x y).shape) :
    (NDArray.where c x y)[j] =
      if c[broadcastIndex c.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes3 h).1
          (shape_where h ▸ hj)) then
        x[broadcastIndex x.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.1 (shape_where h ▸ hj))
      else
        y[broadcastIndex y.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.2 (shape_where h ▸ hj)) :=
  getElem_zipWith3! _ c x y h j hj

section

variable [LE α] [DecidableLE α] [BEq α]

/-- The array API's `clip`: each entry of `x` clipped to the interval from the entry of `lo` to the
entry of `hi`, after broadcasting the three arrays to their common shape (`Scalar.clip`). Panics if
they do not broadcast together.

NaNs propagate. When `x` equals a bound, the result is `x`: `clip (-0.0) 0.0 1.0` is `-0.0`. This
is what the array API specifies, and what NumPy computes when the bounds are scalars; when the
bounds are arrays, NumPy's `clip` returns the bound instead, which differs on signed zeros. -/
@[inline] def clip (x lo hi : NDArray α) : NDArray α := zipWith3! Scalar.clip x lo hi

theorem shape_clip {x lo hi : NDArray α} {r : Shape}
    (h : broadcastShapes3 x.shape lo.shape hi.shape = some r) : (clip x lo hi).shape = r :=
  shape_zipWith3! _ x lo hi h

theorem getElem_clip {x lo hi : NDArray α} {r : Shape}
    (h : broadcastShapes3 x.shape lo.shape hi.shape = some r) (j : List Nat)
    (hj : InBounds j (clip x lo hi).shape) :
    (clip x lo hi)[j] =
      Scalar.clip
        (x[broadcastIndex x.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes3 h).1
          (shape_clip h ▸ hj)))
        (lo[broadcastIndex lo.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.1 (shape_clip h ▸ hj)))
        (hi[broadcastIndex hi.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.2 (shape_clip h ▸ hj))) :=
  getElem_zipWith3! _ x lo hi h j hj

end

end NDArray

end Numeric
