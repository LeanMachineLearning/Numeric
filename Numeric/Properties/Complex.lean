/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Complex
import all Numeric.Complex
public import Numeric.Properties.Storage

/-!
# Properties of `Numeric.Complex`

The theorems about the definitions of `Numeric.Complex`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.Complex`.
-/

public section


universe u

namespace Numeric

namespace Complex

variable {α : Type u}

@[simp] theorem re_ofReal [Zero α] (x : α) : (ofReal x).re = x := by rfl
@[simp] theorem im_ofReal [Zero α] (x : α) : (ofReal x).im = 0 := by rfl

theorem beq_def [BEq α] (z w : Complex α) : (z == w) = (z.re == w.re && z.im == w.im) := by rfl

@[simp] theorem re_conj [Neg α] (z : Complex α) : z.conj.re = z.re := by rfl
@[simp] theorem im_conj [Neg α] (z : Complex α) : z.conj.im = -z.im := by rfl

@[simp] theorem re_neg [Neg α] (z : Complex α) : (-z).re = -z.re := by rfl
@[simp] theorem im_neg [Neg α] (z : Complex α) : (-z).im = -z.im := by rfl
@[simp] theorem re_add [Add α] (z w : Complex α) : (z + w).re = z.re + w.re := by rfl
@[simp] theorem im_add [Add α] (z w : Complex α) : (z + w).im = z.im + w.im := by rfl
@[simp] theorem re_sub [Sub α] (z w : Complex α) : (z - w).re = z.re - w.re := by rfl
@[simp] theorem im_sub [Sub α] (z w : Complex α) : (z - w).im = z.im - w.im := by rfl

@[simp] theorem re_mul [Mul α] [Neg α] [ComplexPart α] (z w : Complex α) :
    (z * w).re = ComplexPart.fma z.re w.re (-(z.im * w.im)) := by rfl

@[simp] theorem im_mul [Mul α] [Neg α] [ComplexPart α] (z w : Complex α) :
    (z * w).im = ComplexPart.fma z.re w.im (z.im * w.re) := by rfl

theorem div_def [Add α] [Sub α] [Mul α] [Div α] [LE α] [DecidableLE α] [BEq α] [Zero α] [One α]
    [ComplexPart α] (z w : Complex α) : z / w = div z w := by rfl

end Complex

end Numeric
