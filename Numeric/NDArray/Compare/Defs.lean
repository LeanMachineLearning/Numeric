/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.Scalar.Ops

/-!
# Comparisons of entries: `closeEntry` and `equalEntry`

The comparisons of two entries that `Numeric.NDArray.Compare` applies to arrays, shared by its
specifications and by their code (`Numeric.NDArray.Compare.Impl`):

* `closeEntry`, NumPy's `isclose` on two entries converted to the type of the comparison
  (`IscloseType`), with the tolerances converted to that type (`CloseFloat`);
* `equalEntry`, the equality of `array_equal`: NaNs equal to each other with `equal_nan` (`HasNaN`).
-/

public section

universe u

namespace Numeric

/-- The floating-point types in which `isclose` computes: conversion of the tolerances. -/
class CloseFloat (β : Type) where
  /-- A Python float as a weak scalar of type `β`. -/
  ofFloat : Float → β

instance : CloseFloat Float := ⟨id⟩
instance : CloseFloat Float32 := ⟨Float.toFloat32⟩

/-- The type in which NumPy's `isclose` compares entries of type `α`: `float64` for integers and
booleans, the type itself for floats. -/
class IscloseType (α : Type) (β : outParam Type) where
  /-- The conversion to the type of the comparison. -/
  toClose : α → β

instance : IscloseType Float Float := ⟨id⟩
instance : IscloseType Float32 Float32 := ⟨id⟩
instance : IscloseType Bool Float := ⟨AsType.cast⟩
instance : IscloseType Int8 Float := ⟨AsType.cast⟩
instance : IscloseType Int16 Float := ⟨AsType.cast⟩
instance : IscloseType Int32 Float := ⟨AsType.cast⟩
instance : IscloseType Int64 Float := ⟨AsType.cast⟩
instance : IscloseType UInt8 Float := ⟨AsType.cast⟩
instance : IscloseType UInt16 Float := ⟨AsType.cast⟩
instance : IscloseType UInt32 Float := ⟨AsType.cast⟩
instance : IscloseType UInt64 Float := ⟨AsType.cast⟩

/-- NumPy's `isclose` on two converted entries:
`(|x - y| ≤ atol + rtol * |y| ∧ isfinite y) ∨ x == y ∨ (equal_nan ∧ isnan x ∧ isnan y)`. -/
@[expose] def closeEntry {β : Type} [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β] [LE β]
    [DecidableLE β] [BEq β] (rtol atol : Float) (equalNan : Bool) (x y : β) : Bool :=
  (decide (NumOps.abs (x - y) ≤ CloseFloat.ofFloat atol + CloseFloat.ofFloat rtol * NumOps.abs y) &&
      NumOps.isfinite y) ||
    x == y || (equalNan && NumOps.isnan x && NumOps.isnan y)

/-- Whether an entry is NaN: never for integers and booleans. -/
class HasNaN (α : Type) where
  isNaN : α → Bool

instance : HasNaN Float := ⟨Float.isNaN⟩
instance : HasNaN Float32 := ⟨Float32.isNaN⟩
instance : HasNaN Bool := ⟨fun _ => false⟩
instance : HasNaN Int8 := ⟨fun _ => false⟩
instance : HasNaN Int16 := ⟨fun _ => false⟩
instance : HasNaN Int32 := ⟨fun _ => false⟩
instance : HasNaN Int64 := ⟨fun _ => false⟩
instance : HasNaN UInt8 := ⟨fun _ => false⟩
instance : HasNaN UInt16 := ⟨fun _ => false⟩
instance : HasNaN UInt32 := ⟨fun _ => false⟩
instance : HasNaN UInt64 := ⟨fun _ => false⟩

/-- The equality of `array_equal`: equal, or both NaN with `equal_nan`. -/
@[expose] def equalEntry {α : Type} [BEq α] [HasNaN α] (equalNan : Bool) (x y : α) : Bool :=
  x == y || (equalNan && HasNaN.isNaN x && HasNaN.isNaN y)

end Numeric
