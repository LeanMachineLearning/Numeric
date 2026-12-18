/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
import all Numeric.Cast
public import Numeric.Properties.Promotion

/-!
# Properties of `Numeric.Cast`

The theorems about the definitions of `Numeric.Cast`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.Cast`.
-/

public section


namespace Numeric

namespace CastTarget

/-! A boolean casts to `1` or `0`. -/

theorem ofBool_int8 (b : Bool) : (ofBool b : Int8) = if b then 1 else 0 := rfl

theorem ofBool_int16 (b : Bool) : (ofBool b : Int16) = if b then 1 else 0 := rfl

theorem ofBool_int32 (b : Bool) : (ofBool b : Int32) = if b then 1 else 0 := rfl

theorem ofBool_int64 (b : Bool) : (ofBool b : Int64) = if b then 1 else 0 := rfl

theorem ofBool_uint8 (b : Bool) : (ofBool b : UInt8) = if b then 1 else 0 := rfl

theorem ofBool_uint16 (b : Bool) : (ofBool b : UInt16) = if b then 1 else 0 := rfl

theorem ofBool_uint32 (b : Bool) : (ofBool b : UInt32) = if b then 1 else 0 := rfl

theorem ofBool_uint64 (b : Bool) : (ofBool b : UInt64) = if b then 1 else 0 := rfl

theorem ofBool_float32 (b : Bool) : (ofBool b : Float32) = if b then 1 else 0 := by
  cases b <;> rfl

theorem ofBool_float (b : Bool) : (ofBool b : Float) = if b then 1 else 0 := by
  cases b <;> rfl

end CastTarget

namespace ComplexCastTarget

end ComplexCastTarget

namespace AsType

open CastTarget ComplexCastTarget

variable {β : Type}

end AsType

/-! ### Arrays -/

namespace NDArray

variable {α : Type} [Storage α]

@[simp] theorem shape_astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) :
    (a.astype β).shape = a.shape := by rfl

@[simp] theorem getElem_astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) (i : List Nat)
    (h : InBounds i (a.astype β).shape) : (a.astype β)[i] = AsType.cast (a[i]'(by simpa using h)) :=
  getElem_map _ a i h

end NDArray

namespace DType

theorem isSome_cast? (src dst : DType) : (cast? src dst).isSome = castable src dst := by
  cases src <;> cases dst <;> rfl

/-- Safe casts are always allowed. -/
theorem castable_of_canCast {src dst : DType} (h : canCast src dst) : castable src dst := by
  revert h
  cases src <;> cases dst <;> decide

theorem isSome_finfo? (dt : DType) :
    (finfo? dt).isSome ↔ dt.kind = .float ∨ dt.kind = .complex := by
  cases dt <;> decide

theorem isSome_iinfo? (dt : DType) : (iinfo? dt).isSome ↔ dt.kind = .int ∨ dt.kind = .uint := by
  cases dt <;> decide

end DType

end Numeric
