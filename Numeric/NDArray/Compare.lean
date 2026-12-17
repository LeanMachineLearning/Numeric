/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.Scalar.Ops
public import Numeric.NDArray.Broadcast
import all Numeric.NDArray.Broadcast

/-!
# Comparisons of arrays: `isclose`, `allclose`, `array_equal`, `array_equiv`

* `isclose?` is NumPy's `isclose(a, b, rtol, atol, equal_nan)` for arrays of the same data type:
  entry by entry after broadcasting, `|x - y| ≤ atol + rtol * |y|` with `y` finite, or `x == y`, or
  (with `equal_nan`) both NaN (`closeEntry`). As in NumPy, integers and booleans are compared in
  `float64` (`IscloseType`), and on `float32` the tolerances are rounded to `float32`.
* `allclose?` is whether all the entries of `isclose?` are true.
* `arrayEqual` is NumPy's `array_equal(a, b, equal_nan)`: same shape and equal entries, NaNs equal to
  each other with `equal_nan` (`HasNaN`).
* `arrayEquiv` is NumPy's `array_equiv(a, b)`: the shapes broadcast together and the broadcast
  entries are equal.

They are compositions of `zipWith?` and of lists, exposed so that the kernel evaluates them.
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

namespace NDArray

variable {α β : Type} [Storage α]

/-- NumPy's `isclose(a, b, rtol, atol, equal_nan)`, for arrays of the same data type. `none` if the
shapes do not broadcast together. -/
@[expose] def isclose? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β] [LE β]
    [DecidableLE β] [BEq β] (a b : NDArray α) (rtol : Float := 1e-5) (atol : Float := 1e-8)
    (equalNan : Bool := false) : Option (NDArray Bool) :=
  zipWith? (fun x y => closeEntry rtol atol equalNan (IscloseType.toClose x : β)
    (IscloseType.toClose y)) a b

/-- NumPy's `allclose`: whether all the entries of `isclose?` are true. -/
@[expose] def allclose? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β] [LE β]
    [DecidableLE β] [BEq β] (a b : NDArray α) (rtol : Float := 1e-5) (atol : Float := 1e-8)
    (equalNan : Bool := false) : Option Bool :=
  (isclose? a b rtol atol equalNan).map fun r => r.toList.all id

/-- NumPy's `array_equal(a, b, equal_nan)`: the same shape and equal entries (`arrayEqual_iff`). -/
@[expose] def arrayEqual [BEq α] [HasNaN α] (a b : NDArray α) (equalNan : Bool := false) : Bool :=
  a.shape == b.shape && (a.toList.zip b.toList).all fun p => equalEntry equalNan p.1 p.2

/-- NumPy's `array_equiv(a, b)`: the shapes broadcast together and the broadcast entries are equal. -/
@[expose] def arrayEquiv [BEq α] (a b : NDArray α) : Bool :=
  match zipWith? (fun x y => x == y) a b with
  | some r => r.toList.all id
  | none => false

end NDArray

end Numeric
