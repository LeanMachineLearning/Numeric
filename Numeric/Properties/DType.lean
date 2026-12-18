/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.DType
import all Numeric.DType
public import Numeric.Properties.NDArray.Basic
public import Numeric.Properties.Complex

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

/-- The conversions of `HasDType α` are inverse to each other: `ofAny?` recovers exactly the arrays
that `toAny` tags with the data type of `α`. -/
class LawfulHasDType (α : Type) [Storage α] [HasDType α] : Prop where
  /-- `toAny` tags an array with the data type of `α`. -/
  dtype_toAny (a : NDArray α) : (HasDType.toAny a).dtype = HasDType.dtype α
  /-- `ofAny?` succeeds exactly on the arrays made by `toAny`, and returns their array. -/
  ofAny?_eq_some_iff (b : AnyNDArray) (a : NDArray α) :
    HasDType.ofAny? b = some a ↔ b = HasDType.toAny a

namespace LawfulHasDType

variable {α : Type} [Storage α] [HasDType α] [LawfulHasDType α]

/-- `ofAny?` inverts `toAny`. -/
@[simp] theorem ofAny?_toAny (a : NDArray α) : HasDType.ofAny? (HasDType.toAny a) = some a :=
  (ofAny?_eq_some_iff _ a).2 rfl

end LawfulHasDType

instance : LawfulHasDType Bool where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Int8 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Int16 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Int32 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Int64 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType UInt8 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType UInt16 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType UInt32 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType UInt64 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Float32 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Float where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Complex64 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

instance : LawfulHasDType Complex128 where
  dtype_toAny _ := rfl
  ofAny?_eq_some_iff b a := by
    obtain ⟨dt, x⟩ := b
    cases dt <;> simp [HasDType.ofAny?, HasDType.toAny, eq_comm]

namespace AnyNDArray

end AnyNDArray

end Numeric
