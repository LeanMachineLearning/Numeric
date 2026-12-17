/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Elementwise
import all Numeric.NDArray.Elementwise
public import Numeric.Spec.NDArray.Broadcast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Elementwise`

The theorems about the definitions of `Numeric.NDArray.Elementwise`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Elementwise`.
-/

public section


universe u v w x

namespace Numeric

theorem broadcastShapes3_of_eq {s t u : Shape} (h₁ : s = u) (h₂ : t = u) :
    broadcastShapes3 s t u = some u := by
  simp [broadcastShapes3, h₁, h₂, broadcastShapes_self]

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]
  [Storage δ]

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

@[simp] theorem shape_zipWith3 (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β) (c : NDArray γ)
    (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r) :
    (zipWith3 f a b c r h).shape = r := by
  unfold zipWith3
  split <;> rfl

@[simp] theorem getElem_zipWith3 (f : α → β → γ → δ) (a : NDArray α) (b : NDArray β)
    (c : NDArray γ) (r : Shape) (h : broadcastShapes3 a.shape b.shape c.shape = some r)
    (j : List Nat) (hj : InBounds j (zipWith3 f a b c r h).shape) :
    (zipWith3 f a b c r h)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).1 (by simpa using hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.1 (by simpa using hj)))
        (c[broadcastIndex c.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes3 h).2.2 (by simpa using hj))) := by
  by_cases hr : r = []
  · have e : zipWith3 f a b c r h = zipWith3Gen f a b c r h := by
      unfold zipWith3; simp only [hr, ↓reduceDIte]
    rw [getElem_of_eq e]
    exact getElem_ofFn _ _ j _
  · have e : zipWith3 f a b c r h = zipWith3Rows f a b c r (broadcastsTo_of_broadcastShapes3 h).1
        (broadcastsTo_of_broadcastShapes3 h).2.1 (broadcastsTo_of_broadcastShapes3 h).2.2 hr := by
      unfold zipWith3; simp only [hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWith3Rows]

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

@[simp] theorem positive_eq (a : NDArray α) : positive a = a := by rfl

@[simp] theorem shape_positive (a : NDArray α) : (positive a).shape = a.shape := by rfl

@[simp] theorem getElem_positive (a : NDArray α) (j : List Nat)
    (hj : InBounds j (positive a).shape) : (positive a)[j] = a[j]'(by simpa using hj) := by rfl

/-! ### Unary functions -/

section

variable [NumOps α]

@[simp] theorem shape_abs (a : NDArray α) : (abs a).shape = a.shape := by rfl

@[simp] theorem getElem_abs (a : NDArray α) (j : List Nat) (hj : InBounds j (abs a).shape) :
    (abs a)[j] = NumOps.abs (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_floor (a : NDArray α) : (floor a).shape = a.shape := by rfl

@[simp] theorem getElem_floor (a : NDArray α) (j : List Nat) (hj : InBounds j (floor a).shape) :
    (floor a)[j] = NumOps.floor (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_ceil (a : NDArray α) : (ceil a).shape = a.shape := by rfl

@[simp] theorem getElem_ceil (a : NDArray α) (j : List Nat) (hj : InBounds j (ceil a).shape) :
    (ceil a)[j] = NumOps.ceil (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_trunc (a : NDArray α) : (trunc a).shape = a.shape := by rfl

@[simp] theorem getElem_trunc (a : NDArray α) (j : List Nat) (hj : InBounds j (trunc a).shape) :
    (trunc a)[j] = NumOps.trunc (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_round (a : NDArray α) : (round a).shape = a.shape := by rfl

@[simp] theorem getElem_round (a : NDArray α) (j : List Nat) (hj : InBounds j (round a).shape) :
    (round a)[j] = NumOps.round (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_isnan (a : NDArray α) : (isnan a).shape = a.shape := by rfl

@[simp] theorem getElem_isnan (a : NDArray α) (j : List Nat) (hj : InBounds j (isnan a).shape) :
    (isnan a)[j] = NumOps.isnan (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

@[simp] theorem shape_isinf (a : NDArray α) : (isinf a).shape = a.shape := by rfl

@[simp] theorem getElem_isinf (a : NDArray α) (j : List Nat) (hj : InBounds j (isinf a).shape) :
    (isinf a)[j] = NumOps.isinf (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

@[simp] theorem shape_isfinite (a : NDArray α) : (isfinite a).shape = a.shape := by rfl

@[simp] theorem getElem_isfinite (a : NDArray α) (j : List Nat)
    (hj : InBounds j (isfinite a).shape) :
    (isfinite a)[j] = NumOps.isfinite (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

end

section

variable [Mul α]

@[simp] theorem shape_square (a : NDArray α) : (square a).shape = a.shape := by rfl

@[simp] theorem getElem_square (a : NDArray α) (j : List Nat) (hj : InBounds j (square a).shape) :
    (square a)[j] = (a[j]'(by simpa using hj)) * (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

end

section

variable [One α] [Div α]

@[simp] theorem shape_reciprocal (a : NDArray α) : (reciprocal a).shape = a.shape := by rfl

@[simp] theorem getElem_reciprocal (a : NDArray α) (j : List Nat)
    (hj : InBounds j (reciprocal a).shape) :
    (reciprocal a)[j] = 1 / (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

end

section

variable [LT α] [DecidableLT α] [BEq α] [OfNat α 0] [OfNat α 1] [Neg α]

@[simp] theorem shape_sign (a : NDArray α) : (sign a).shape = a.shape := by rfl

@[simp] theorem getElem_sign (a : NDArray α) (j : List Nat) (hj : InBounds j (sign a).shape) :
    (sign a)[j] = Scalar.sign (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

end

section

variable [FloatOps α]

@[simp] theorem shape_signbit (a : NDArray α) : (signbit a).shape = a.shape := by rfl

@[simp] theorem getElem_signbit (a : NDArray α) (j : List Nat) (hj : InBounds j (signbit a).shape) :
    (signbit a)[j] = FloatOps.signbit (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

@[simp] theorem shape_sqrt (a : NDArray α) : (sqrt a).shape = a.shape := by rfl

@[simp] theorem getElem_sqrt (a : NDArray α) (j : List Nat) (hj : InBounds j (sqrt a).shape) :
    (sqrt a)[j] = FloatOps.sqrt (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_exp (a : NDArray α) : (exp a).shape = a.shape := by rfl

@[simp] theorem getElem_exp (a : NDArray α) (j : List Nat) (hj : InBounds j (exp a).shape) :
    (exp a)[j] = FloatOps.exp (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_expm1 (a : NDArray α) : (expm1 a).shape = a.shape := by rfl

@[simp] theorem getElem_expm1 (a : NDArray α) (j : List Nat) (hj : InBounds j (expm1 a).shape) :
    (expm1 a)[j] = FloatOps.expm1 (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_log (a : NDArray α) : (log a).shape = a.shape := by rfl

@[simp] theorem getElem_log (a : NDArray α) (j : List Nat) (hj : InBounds j (log a).shape) :
    (log a)[j] = FloatOps.log (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_log1p (a : NDArray α) : (log1p a).shape = a.shape := by rfl

@[simp] theorem getElem_log1p (a : NDArray α) (j : List Nat) (hj : InBounds j (log1p a).shape) :
    (log1p a)[j] = FloatOps.log1p (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_log2 (a : NDArray α) : (log2 a).shape = a.shape := by rfl

@[simp] theorem getElem_log2 (a : NDArray α) (j : List Nat) (hj : InBounds j (log2 a).shape) :
    (log2 a)[j] = FloatOps.log2 (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_log10 (a : NDArray α) : (log10 a).shape = a.shape := by rfl

@[simp] theorem getElem_log10 (a : NDArray α) (j : List Nat) (hj : InBounds j (log10 a).shape) :
    (log10 a)[j] = FloatOps.log10 (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_sin (a : NDArray α) : (sin a).shape = a.shape := by rfl

@[simp] theorem getElem_sin (a : NDArray α) (j : List Nat) (hj : InBounds j (sin a).shape) :
    (sin a)[j] = FloatOps.sin (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_cos (a : NDArray α) : (cos a).shape = a.shape := by rfl

@[simp] theorem getElem_cos (a : NDArray α) (j : List Nat) (hj : InBounds j (cos a).shape) :
    (cos a)[j] = FloatOps.cos (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_tan (a : NDArray α) : (tan a).shape = a.shape := by rfl

@[simp] theorem getElem_tan (a : NDArray α) (j : List Nat) (hj : InBounds j (tan a).shape) :
    (tan a)[j] = FloatOps.tan (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_asin (a : NDArray α) : (asin a).shape = a.shape := by rfl

@[simp] theorem getElem_asin (a : NDArray α) (j : List Nat) (hj : InBounds j (asin a).shape) :
    (asin a)[j] = FloatOps.asin (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_acos (a : NDArray α) : (acos a).shape = a.shape := by rfl

@[simp] theorem getElem_acos (a : NDArray α) (j : List Nat) (hj : InBounds j (acos a).shape) :
    (acos a)[j] = FloatOps.acos (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_atan (a : NDArray α) : (atan a).shape = a.shape := by rfl

@[simp] theorem getElem_atan (a : NDArray α) (j : List Nat) (hj : InBounds j (atan a).shape) :
    (atan a)[j] = FloatOps.atan (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_sinh (a : NDArray α) : (sinh a).shape = a.shape := by rfl

@[simp] theorem getElem_sinh (a : NDArray α) (j : List Nat) (hj : InBounds j (sinh a).shape) :
    (sinh a)[j] = FloatOps.sinh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_cosh (a : NDArray α) : (cosh a).shape = a.shape := by rfl

@[simp] theorem getElem_cosh (a : NDArray α) (j : List Nat) (hj : InBounds j (cosh a).shape) :
    (cosh a)[j] = FloatOps.cosh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_tanh (a : NDArray α) : (tanh a).shape = a.shape := by rfl

@[simp] theorem getElem_tanh (a : NDArray α) (j : List Nat) (hj : InBounds j (tanh a).shape) :
    (tanh a)[j] = FloatOps.tanh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_asinh (a : NDArray α) : (asinh a).shape = a.shape := by rfl

@[simp] theorem getElem_asinh (a : NDArray α) (j : List Nat) (hj : InBounds j (asinh a).shape) :
    (asinh a)[j] = FloatOps.asinh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_acosh (a : NDArray α) : (acosh a).shape = a.shape := by rfl

@[simp] theorem getElem_acosh (a : NDArray α) (j : List Nat) (hj : InBounds j (acosh a).shape) :
    (acosh a)[j] = FloatOps.acosh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_atanh (a : NDArray α) : (atanh a).shape = a.shape := by rfl

@[simp] theorem getElem_atanh (a : NDArray α) (j : List Nat) (hj : InBounds j (atanh a).shape) :
    (atanh a)[j] = FloatOps.atanh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

end

section

variable [BitOps α]

@[simp] theorem shape_bitwiseInvert (a : NDArray α) : (bitwiseInvert a).shape = a.shape := by rfl

@[simp] theorem getElem_bitwiseInvert (a : NDArray α) (j : List Nat)
    (hj : InBounds j (bitwiseInvert a).shape) :
    (bitwiseInvert a)[j] = BitOps.bitwiseInvert (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

end

/-! ### Binary functions -/

section

variable [Div α]

theorem shape_divide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (divide a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_divide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (divide a b).shape) :
    (divide a b)[j] =
      (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_divide h ▸ hj))) /
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_divide h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

section

variable [NumOps α]

theorem shape_floorDivide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (floorDivide a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_floorDivide {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (floorDivide a b).shape) :
    (floorDivide a b)[j] =
      NumOps.floorDivide
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_floorDivide h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_floorDivide h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_remainder {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (remainder a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_remainder {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (remainder a b).shape) :
    (remainder a b)[j] =
      NumOps.remainder
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_remainder h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_remainder h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_pow {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (pow a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_pow {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (pow a b).shape) :
    (pow a b)[j] =
      NumOps.pow
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_pow h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_pow h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

section

variable [LT α] [DecidableLT α] [BEq α]

theorem shape_maximum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (maximum a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_maximum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (maximum a b).shape) :
    (maximum a b)[j] =
      Scalar.maximum
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_maximum h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_maximum h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_minimum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (minimum a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_minimum {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (minimum a b).shape) :
    (minimum a b)[j] =
      Scalar.minimum
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_minimum h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_minimum h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

section

variable [FloatOps α]

theorem shape_atan2 {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (atan2 a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_atan2 {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (atan2 a b).shape) :
    (atan2 a b)[j] =
      FloatOps.atan2
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_atan2 h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_atan2 h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_hypot {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (hypot a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_hypot {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (hypot a b).shape) :
    (hypot a b)[j] =
      FloatOps.hypot
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_hypot h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_hypot h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_copysign {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (copysign a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_copysign {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (copysign a b).shape) :
    (copysign a b)[j] =
      FloatOps.copysign
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_copysign h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_copysign h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_nextafter {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (nextafter a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_nextafter {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (nextafter a b).shape) :
    (nextafter a b)[j] =
      FloatOps.nextafter
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_nextafter h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_nextafter h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_logaddexp {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logaddexp a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_logaddexp {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logaddexp a b).shape) :
    (logaddexp a b)[j] =
      FloatOps.logaddexp
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logaddexp h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logaddexp h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

section

variable [BEq α]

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

theorem shape_bitwiseAnd {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseAnd a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_bitwiseAnd {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseAnd a b).shape) :
    (bitwiseAnd a b)[j] =
      BitOps.bitwiseAnd
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseAnd h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseAnd h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_bitwiseOr {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseOr a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_bitwiseOr {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseOr a b).shape) :
    (bitwiseOr a b)[j] =
      BitOps.bitwiseOr
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseOr h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseOr h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_bitwiseXor {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseXor a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_bitwiseXor {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseXor a b).shape) :
    (bitwiseXor a b)[j] =
      BitOps.bitwiseXor
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseXor h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseXor h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

section

variable [ShiftOps α]

theorem shape_bitwiseLeftShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseLeftShift a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_bitwiseLeftShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseLeftShift a b).shape) :
    (bitwiseLeftShift a b)[j] =
      ShiftOps.leftShift
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseLeftShift h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseLeftShift h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_bitwiseRightShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (bitwiseRightShift a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_bitwiseRightShift {a b : NDArray α} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (bitwiseRightShift a b).shape) :
    (bitwiseRightShift a b)[j] =
      ShiftOps.rightShift
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_bitwiseRightShift h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_bitwiseRightShift h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

@[simp] theorem shape_logicalNot (a : NDArray Bool) : (logicalNot a).shape = a.shape := by rfl

@[simp] theorem getElem_logicalNot (a : NDArray Bool) (j : List Nat)
    (hj : InBounds j (logicalNot a).shape) :
    (logicalNot a)[j] = !(a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

theorem shape_logicalAnd {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logicalAnd a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_logicalAnd {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logicalAnd a b).shape) :
    (logicalAnd a b)[j] =
      ((a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logicalAnd h ▸ hj))) &&
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logicalAnd h ▸ hj)))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_logicalOr {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logicalOr a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_logicalOr {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logicalOr a b).shape) :
    (logicalOr a b)[j] =
      ((a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logicalOr h ▸ hj))) ||
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logicalOr h ▸ hj)))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_logicalXor {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (logicalXor a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_logicalXor {a b : NDArray Bool} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (logicalXor a b).shape) :
    (logicalXor a b)[j] =
      xor
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_logicalXor h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_logicalXor h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

/-! ### Complex arrays -/

section

variable {α : Type u} [Storage α]

@[simp] theorem shape_real (a : NDArray (Complex α)) : (real a).shape = a.shape := by rfl

@[simp] theorem getElem_real (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (real a).shape) :
    (real a)[j] = (a[j]'(by simpa using hj)).re :=
  getElem_map _ a j hj

@[simp] theorem shape_imag (a : NDArray (Complex α)) : (imag a).shape = a.shape := by rfl

@[simp] theorem getElem_imag (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (imag a).shape) :
    (imag a)[j] = (a[j]'(by simpa using hj)).im :=
  getElem_map _ a j hj

omit [Storage α] in
@[simp] theorem shape_conj [Neg α] (a : NDArray (Complex α)) : (conj a).shape = a.shape := by rfl

omit [Storage α] in
@[simp] theorem getElem_conj [Neg α] (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (conj a).shape) :
    (conj a)[j] = Complex.conj (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

end

section

variable {α : Type} [ComplexFloat α]

@[simp] theorem shape_cisnan (a : NDArray (Complex α)) : (cisnan a).shape = a.shape := by rfl

@[simp] theorem getElem_cisnan (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cisnan a).shape) :
    (cisnan a)[j] = Complex.isNaN (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

@[simp] theorem shape_cisinf (a : NDArray (Complex α)) : (cisinf a).shape = a.shape := by rfl

@[simp] theorem getElem_cisinf (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cisinf a).shape) :
    (cisinf a)[j] = Complex.isInf (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

@[simp] theorem shape_cisfinite (a : NDArray (Complex α)) : (cisfinite a).shape = a.shape := by rfl

@[simp] theorem getElem_cisfinite (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cisfinite a).shape) :
    (cisfinite a)[j] = Complex.isFinite (a[j]'(by simpa using hj)) :=
  getElem_map _ a j hj

@[simp] theorem shape_cround (a : NDArray (Complex α)) : (cround a).shape = a.shape := by rfl

@[simp] theorem getElem_cround (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cround a).shape) :
    (cround a)[j] = Complex.rint (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_csign (a : NDArray (Complex α)) : (csign a).shape = a.shape := by rfl

@[simp] theorem getElem_csign (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (csign a).shape) :
    (csign a)[j] = Complex.sign (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_creciprocal (a : NDArray (Complex α)) : (creciprocal a).shape = a.shape := by rfl

@[simp] theorem getElem_creciprocal (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (creciprocal a).shape) :
    (creciprocal a)[j] = Complex.reciprocal (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_csqrt (a : NDArray (Complex α)) : (csqrt a).shape = a.shape := by rfl

@[simp] theorem getElem_csqrt (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (csqrt a).shape) :
    (csqrt a)[j] = Complex.sqrt (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_cexp (a : NDArray (Complex α)) : (cexp a).shape = a.shape := by rfl

@[simp] theorem getElem_cexp (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cexp a).shape) :
    (cexp a)[j] = Complex.exp (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_cexpm1 (a : NDArray (Complex α)) : (cexpm1 a).shape = a.shape := by rfl

@[simp] theorem getElem_cexpm1 (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cexpm1 a).shape) :
    (cexpm1 a)[j] = Complex.expm1 (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_clog (a : NDArray (Complex α)) : (clog a).shape = a.shape := by rfl

@[simp] theorem getElem_clog (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (clog a).shape) :
    (clog a)[j] = Complex.log (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_clog1p (a : NDArray (Complex α)) : (clog1p a).shape = a.shape := by rfl

@[simp] theorem getElem_clog1p (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (clog1p a).shape) :
    (clog1p a)[j] = Complex.log1p (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_clog2 (a : NDArray (Complex α)) : (clog2 a).shape = a.shape := by rfl

@[simp] theorem getElem_clog2 (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (clog2 a).shape) :
    (clog2 a)[j] = Complex.log2 (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_clog10 (a : NDArray (Complex α)) : (clog10 a).shape = a.shape := by rfl

@[simp] theorem getElem_clog10 (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (clog10 a).shape) :
    (clog10 a)[j] = Complex.log10 (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_csin (a : NDArray (Complex α)) : (csin a).shape = a.shape := by rfl

@[simp] theorem getElem_csin (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (csin a).shape) :
    (csin a)[j] = Complex.sin (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_ccos (a : NDArray (Complex α)) : (ccos a).shape = a.shape := by rfl

@[simp] theorem getElem_ccos (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (ccos a).shape) :
    (ccos a)[j] = Complex.cos (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_ctan (a : NDArray (Complex α)) : (ctan a).shape = a.shape := by rfl

@[simp] theorem getElem_ctan (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (ctan a).shape) :
    (ctan a)[j] = Complex.tan (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_csinh (a : NDArray (Complex α)) : (csinh a).shape = a.shape := by rfl

@[simp] theorem getElem_csinh (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (csinh a).shape) :
    (csinh a)[j] = Complex.sinh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_ccosh (a : NDArray (Complex α)) : (ccosh a).shape = a.shape := by rfl

@[simp] theorem getElem_ccosh (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (ccosh a).shape) :
    (ccosh a)[j] = Complex.cosh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_ctanh (a : NDArray (Complex α)) : (ctanh a).shape = a.shape := by rfl

@[simp] theorem getElem_ctanh (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (ctanh a).shape) :
    (ctanh a)[j] = Complex.tanh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_casin (a : NDArray (Complex α)) : (casin a).shape = a.shape := by rfl

@[simp] theorem getElem_casin (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (casin a).shape) :
    (casin a)[j] = Complex.asin (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_cacos (a : NDArray (Complex α)) : (cacos a).shape = a.shape := by rfl

@[simp] theorem getElem_cacos (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cacos a).shape) :
    (cacos a)[j] = Complex.acos (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_catan (a : NDArray (Complex α)) : (catan a).shape = a.shape := by rfl

@[simp] theorem getElem_catan (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (catan a).shape) :
    (catan a)[j] = Complex.atan (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_casinh (a : NDArray (Complex α)) : (casinh a).shape = a.shape := by rfl

@[simp] theorem getElem_casinh (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (casinh a).shape) :
    (casinh a)[j] = Complex.asinh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_cacosh (a : NDArray (Complex α)) : (cacosh a).shape = a.shape := by rfl

@[simp] theorem getElem_cacosh (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (cacosh a).shape) :
    (cacosh a)[j] = Complex.acosh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

@[simp] theorem shape_catanh (a : NDArray (Complex α)) : (catanh a).shape = a.shape := by rfl

@[simp] theorem getElem_catanh (a : NDArray (Complex α)) (j : List Nat)
    (hj : InBounds j (catanh a).shape) :
    (catanh a)[j] = Complex.atanh (a[j]'(by simpa using hj)) :=
  getElem_mapSame _ a j hj

theorem shape_cpow {a b : NDArray (Complex α)} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (cpow a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_cpow {a b : NDArray (Complex α)} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (cpow a b).shape) :
    (cpow a b)[j] =
      Complex.pow
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_cpow h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_cpow h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_cmaximum {a b : NDArray (Complex α)} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (cmaximum a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_cmaximum {a b : NDArray (Complex α)} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (cmaximum a b).shape) :
    (cmaximum a b)[j] =
      Complex.maximum
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_cmaximum h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_cmaximum h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

theorem shape_cminimum {a b : NDArray (Complex α)} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) : (cminimum a b).shape = r :=
  shape_zipWithSame! _ a b h

theorem getElem_cminimum {a b : NDArray (Complex α)} {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (cminimum a b).shape) :
    (cminimum a b)[j] =
      Complex.minimum
        (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_cminimum h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_cminimum h ▸ hj))) :=
  getElem_zipWithSame! _ a b h j hj

end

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
