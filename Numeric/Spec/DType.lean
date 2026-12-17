/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.DType
import all Numeric.DType
public import Numeric.Spec.NDArray.Basic
public import Numeric.Spec.Complex

/-!
# Properties of `Numeric.DType`

The theorems about the definitions of `Numeric.DType`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.DType`.
-/

public section


namespace Numeric

namespace DType

theorem mem_all (dt : DType) : dt ∈ all := by
  cases dt <;> simp [all]

@[simp] theorem isdtype_nil (dt : DType) : isdtype dt [] = false := by
  simp [isdtype]

theorem isdtype_cons (dt : DType) (k : KindArg) (ks : List KindArg) :
    isdtype dt (k :: ks) = (k.contains dt || isdtype dt ks) := by
  simp [isdtype]

/-- The integral kind is the union of the signed and unsigned integer kinds. -/
theorem contains_integral (dt : DType) :
    KindArg.integral.contains dt =
      (KindArg.signedInteger.contains dt || KindArg.unsignedInteger.contains dt) := by
  cases dt <;> rfl

/-- The numeric kind holds every data type but `bool`, and is the union of the integral, real
floating and complex floating kinds. -/
theorem contains_numeric (dt : DType) :
    KindArg.numeric.contains dt = (KindArg.integral.contains dt || KindArg.realFloating.contains dt ||
      KindArg.complexFloating.contains dt) := by
  cases dt <;> rfl

@[simp] theorem contains_dtype (d dt : DType) : (KindArg.dtype d).contains dt = (dt == d) := by
  rfl

/-- Every data type is of exactly one of the kinds bool, signed integer, unsigned integer, real
floating and complex floating. -/
theorem kind_partition (dt : DType) :
    [KindArg.bool, .signedInteger, .unsignedInteger, .realFloating, .complexFloating].countP
      (·.contains dt) = 1 := by
  cases dt <;> rfl

end DType

namespace AnyNDArray

end AnyNDArray

end Numeric
