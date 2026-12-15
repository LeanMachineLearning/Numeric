/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Promotion

/-!
# Casting

`NDArray.astype β a` converts the entries of `a` to the type `β`, as NumPy's `astype`, through the
class `AsType α β`. `AnyNDArray.astype? a dt` does the same for an array whose data type is known only
when the program runs. The conversions are those of NumPy (C casts):

* to `bool`: `x ≠ 0`, so that NaN gives `true`; a complex number gives `true` unless both its parts
  are zero;
* from `bool`: `0` or `1`;
* between integer types: the value modulo `2 ^ bits`, in the range of the target (wraparound);
* from an integer type to a floating-point type: the nearest floating-point number (ties to even);
* from a floating-point type to an integer type: truncation toward zero. When the truncated value
  is out of the range of the target, or the value is NaN, C leaves the result undefined, and NumPy's
  result depends on the CPU and the size of the target. Numeric saturates: it returns the least or
  the greatest value of the target, and `0` for NaN (Lean's `Float.toInt8`, `Float.toUInt8`, …);
* between floating-point types: `float32` to `float64` is exact, `float64` to `float32` rounds to
  the nearest (ties to even); real numbers become complex numbers with imaginary part `+0`, and the
  parts of complex numbers are converted as real numbers.

Casting a complex array to a real data type other than `bool` is rejected, as in the array API
standard: NumPy discards the imaginary part with a `ComplexWarning`.

This file also defines `finfo` and `iinfo`, the limits of the floating-point and integer types.
-/

@[expose] public section

namespace Numeric

/-- A type that the entries of real data types cast to: conversions from booleans, from 64-bit
integers (every integer type extends to `Int64` or `UInt64` without changing values) and from
floating-point numbers. -/
class CastTarget (β : Type) where
  ofBool : Bool → β
  ofInt64 : Int64 → β
  ofUInt64 : UInt64 → β
  ofFloat32 : Float32 → β
  ofFloat : Float → β

/-- A type that complex numbers cast to: the complex types and `Bool`. -/
class ComplexCastTarget (β : Type) where
  ofComplex64 : Complex64 → β
  ofComplex128 : Complex128 → β

/-- Casts from `α` to `β`, as NumPy's `astype`. -/
class AsType (α β : Type) where
  /-- The entry of type `β` that an entry of type `α` casts to. -/
  cast : α → β

namespace CastTarget

instance : CastTarget Bool where
  ofBool := id
  ofInt64 x := x != 0
  ofUInt64 x := x != 0
  ofFloat32 x := x != 0
  ofFloat x := x != 0

instance : CastTarget Int8 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toInt8
  ofUInt64 x := x.toUInt8.toInt8
  ofFloat32 x := x.toInt8
  ofFloat x := x.toInt8

instance : CastTarget Int16 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toInt16
  ofUInt64 x := x.toUInt16.toInt16
  ofFloat32 x := x.toInt16
  ofFloat x := x.toInt16

instance : CastTarget Int32 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toInt32
  ofUInt64 x := x.toUInt32.toInt32
  ofFloat32 x := x.toInt32
  ofFloat x := x.toInt32

instance : CastTarget Int64 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x
  ofUInt64 x := x.toInt64
  ofFloat32 x := x.toInt64
  ofFloat x := x.toInt64

instance : CastTarget UInt8 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toUInt64.toUInt8
  ofUInt64 x := x.toUInt8
  ofFloat32 x := x.toUInt8
  ofFloat x := x.toUInt8

instance : CastTarget UInt16 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toUInt64.toUInt16
  ofUInt64 x := x.toUInt16
  ofFloat32 x := x.toUInt16
  ofFloat x := x.toUInt16

instance : CastTarget UInt32 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toUInt64.toUInt32
  ofUInt64 x := x.toUInt32
  ofFloat32 x := x.toUInt32
  ofFloat x := x.toUInt32

instance : CastTarget UInt64 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toUInt64
  ofUInt64 x := x
  ofFloat32 x := x.toUInt64
  ofFloat x := x.toUInt64

instance : CastTarget Float32 where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toFloat32
  ofUInt64 x := x.toFloat32
  ofFloat32 x := x
  ofFloat x := x.toFloat32

instance : CastTarget Float where
  ofBool b := if b then 1 else 0
  ofInt64 x := x.toFloat
  ofUInt64 x := x.toFloat
  ofFloat32 x := x.toFloat
  ofFloat x := x

/-- Real numbers cast to complex numbers with imaginary part `+0`. -/
instance {α : Type} [CastTarget α] [Zero α] : CastTarget (Complex α) where
  ofBool b := .ofReal (ofBool b)
  ofInt64 x := .ofReal (ofInt64 x)
  ofUInt64 x := .ofReal (ofUInt64 x)
  ofFloat32 x := .ofReal (ofFloat32 x)
  ofFloat x := .ofReal (ofFloat x)

end CastTarget

namespace ComplexCastTarget

instance : ComplexCastTarget Bool where
  ofComplex64 z := z.re != 0 || z.im != 0
  ofComplex128 z := z.re != 0 || z.im != 0

instance : ComplexCastTarget Complex64 where
  ofComplex64 z := z
  ofComplex128 z := ⟨z.re.toFloat32, z.im.toFloat32⟩

instance : ComplexCastTarget Complex128 where
  ofComplex64 z := ⟨z.re.toFloat, z.im.toFloat⟩
  ofComplex128 z := z

end ComplexCastTarget

namespace AsType

open CastTarget ComplexCastTarget

variable {β : Type}

instance [CastTarget β] : AsType Bool β := ⟨ofBool⟩
instance [CastTarget β] : AsType Int8 β := ⟨fun x => ofInt64 x.toInt64⟩
instance [CastTarget β] : AsType Int16 β := ⟨fun x => ofInt64 x.toInt64⟩
instance [CastTarget β] : AsType Int32 β := ⟨fun x => ofInt64 x.toInt64⟩
instance [CastTarget β] : AsType Int64 β := ⟨ofInt64⟩
instance [CastTarget β] : AsType UInt8 β := ⟨fun x => ofUInt64 x.toUInt64⟩
instance [CastTarget β] : AsType UInt16 β := ⟨fun x => ofUInt64 x.toUInt64⟩
instance [CastTarget β] : AsType UInt32 β := ⟨fun x => ofUInt64 x.toUInt64⟩
instance [CastTarget β] : AsType UInt64 β := ⟨ofUInt64⟩
instance [CastTarget β] : AsType Float32 β := ⟨ofFloat32⟩
instance [CastTarget β] : AsType Float β := ⟨ofFloat⟩
instance [ComplexCastTarget β] : AsType Complex64 β := ⟨ofComplex64⟩
instance [ComplexCastTarget β] : AsType Complex128 β := ⟨ofComplex128⟩

end AsType

/-! ### Arrays -/

namespace NDArray

variable {α : Type} [Storage α]

/-- The array with the entries of `a` cast to `β`, as NumPy's `a.astype(β)`. -/
def astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) : NDArray β :=
  a.map AsType.cast

@[simp] theorem shape_astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) :
    (a.astype β).shape = a.shape := rfl

@[simp] theorem getElem_astype (β : Type) [Storage β] [AsType α β] (a : NDArray α) (i : List Nat)
    (h : InBounds i (a.astype β).shape) : (a.astype β)[i] = AsType.cast (a[i]'h) :=
  getElem_map _ a i h

end NDArray

namespace DType

instance instCastTarget : (dt : DType) → CastTarget dt.type
  | .bool => inferInstanceAs (CastTarget Bool)
  | .int8 => inferInstanceAs (CastTarget Int8)
  | .int16 => inferInstanceAs (CastTarget Int16)
  | .int32 => inferInstanceAs (CastTarget Int32)
  | .int64 => inferInstanceAs (CastTarget Int64)
  | .uint8 => inferInstanceAs (CastTarget UInt8)
  | .uint16 => inferInstanceAs (CastTarget UInt16)
  | .uint32 => inferInstanceAs (CastTarget UInt32)
  | .uint64 => inferInstanceAs (CastTarget UInt64)
  | .float32 => inferInstanceAs (CastTarget Float32)
  | .float64 => inferInstanceAs (CastTarget Float)
  | .complex64 => inferInstanceAs (CastTarget Complex64)
  | .complex128 => inferInstanceAs (CastTarget Complex128)

/-- The conversion of complex numbers to entries of data type `dt`, if `dt` is a complex type or
`bool`. -/
def complexCastTarget? : (dt : DType) → Option (ComplexCastTarget dt.type)
  | .bool => some inferInstance
  | .complex64 => some (inferInstanceAs (ComplexCastTarget Complex64))
  | .complex128 => some (inferInstanceAs (ComplexCastTarget Complex128))
  | _ => none

/-- Whether arrays of data type `src` can be cast to `dst`: always, except from a complex type to a
real type other than `bool`. -/
def castable (src dst : DType) : Bool :=
  src.kind != .complex || dst.kind == .complex || dst == .bool

/-- The cast of entries of data type `src` to `dst`, as NumPy's `astype`, or `none` from a complex
type to a real type other than `bool`. -/
def cast? (src dst : DType) : Option (src.type → dst.type) :=
  match src with
  | .bool => some (AsType.cast (α := Bool))
  | .int8 => some (AsType.cast (α := Int8))
  | .int16 => some (AsType.cast (α := Int16))
  | .int32 => some (AsType.cast (α := Int32))
  | .int64 => some (AsType.cast (α := Int64))
  | .uint8 => some (AsType.cast (α := UInt8))
  | .uint16 => some (AsType.cast (α := UInt16))
  | .uint32 => some (AsType.cast (α := UInt32))
  | .uint64 => some (AsType.cast (α := UInt64))
  | .float32 => some (AsType.cast (α := Float32))
  | .float64 => some (AsType.cast (α := Float))
  | .complex64 => dst.complexCastTarget?.map fun (_ : ComplexCastTarget dst.type) => AsType.cast (α := Complex64)
  | .complex128 => dst.complexCastTarget?.map fun (_ : ComplexCastTarget dst.type) => AsType.cast (α := Complex128)

theorem isSome_cast? (src dst : DType) : (cast? src dst).isSome = castable src dst := by
  cases src <;> cases dst <;> rfl

/-- Safe casts are always allowed. -/
theorem castable_of_canCast {src dst : DType} (h : canCast src dst) : castable src dst := by
  revert h
  cases src <;> cases dst <;> decide

/-! ### Limits of the data types -/

/-- The limits of a floating-point type, as the array API's `finfo` object. The values are given as
`Float`s, which hold those of `float32` exactly. -/
structure FInfo where
  /-- The number of bits of the type. -/
  bits : Nat
  /-- The difference between `1` and the next representable number. -/
  eps : Float
  /-- The largest finite number. -/
  max : Float
  /-- The smallest (most negative) finite number. -/
  min : Float
  /-- The smallest positive normal number. -/
  smallestNormal : Float
  /-- The floating-point type. -/
  dtype : DType
deriving Repr

/-- The limits of a floating-point type, or of the parts of a complex type, as NumPy's `finfo`;
`none` for the other types. -/
def finfo? : DType → Option FInfo
  | .float32 | .complex64 => some {
      bits := 32
      eps := Float32.toFloat (Float32.ofBits 0x34000000) -- 2 ^ -23
      max := Float32.toFloat (Float32.ofBits 0x7F7FFFFF) -- (2 - 2 ^ -23) * 2 ^ 127
      min := Float32.toFloat (Float32.ofBits 0xFF7FFFFF)
      smallestNormal := Float32.toFloat (Float32.ofBits 0x00800000) -- 2 ^ -126
      dtype := .float32 }
  | .float64 | .complex128 => some {
      bits := 64
      eps := Float.ofBits 0x3CB0000000000000 -- 2 ^ -52
      max := Float.ofBits 0x7FEFFFFFFFFFFFFF -- (2 - 2 ^ -52) * 2 ^ 1023
      min := Float.ofBits 0xFFEFFFFFFFFFFFFF
      smallestNormal := Float.ofBits 0x0010000000000000 -- 2 ^ -1022
      dtype := .float64 }
  | _ => none

/-- The limits of an integer type, as the array API's `iinfo` object. -/
structure IInfo where
  /-- The number of bits of the type. -/
  bits : Nat
  /-- The smallest value. -/
  min : Int
  /-- The largest value. -/
  max : Int
  /-- The integer type. -/
  dtype : DType
deriving Repr, DecidableEq

/-- The limits of an integer type, as NumPy's `iinfo`; `none` for the other types. -/
def iinfo? (dt : DType) : Option IInfo :=
  match dt.kind with
  | .int => some ⟨dt.bits, -2 ^ (dt.bits - 1), 2 ^ (dt.bits - 1) - 1, dt⟩
  | .uint => some ⟨dt.bits, 0, 2 ^ dt.bits - 1, dt⟩
  | _ => none

theorem isSome_finfo? (dt : DType) :
    (finfo? dt).isSome ↔ dt.kind = .float ∨ dt.kind = .complex := by
  cases dt <;> decide

theorem isSome_iinfo? (dt : DType) : (iinfo? dt).isSome ↔ dt.kind = .int ∨ dt.kind = .uint := by
  cases dt <;> decide

end DType

/-! ### Arrays of any data type -/

namespace AnyNDArray

/-- The array with the entries of `a` cast to the data type `dt`, as NumPy's `a.astype(dt)`. Fails
from a complex type to a real type other than `bool`. -/
def astype? (a : AnyNDArray) (dt : DType) : Except String AnyNDArray :=
  match DType.cast? a.dtype dt with
  | some f => .ok ⟨dt, a.arr.map f⟩
  | none => .error s!"cannot cast {a.dtype} to {dt}: complex numbers cast only to complex types and bool"

instance : Inhabited AnyNDArray := ⟨⟨.float64, default⟩⟩

/-- The array with the entries of `a` cast to the data type `dt`, as NumPy's `a.astype(dt)`. Panics
from a complex type to a real type other than `bool`. -/
def astype! (a : AnyNDArray) (dt : DType) : AnyNDArray :=
  match a.astype? dt with
  | .ok b => b
  | .error e => panic! e

theorem astype?_eq_ok {a : AnyNDArray} {dt : DType} {f : a.dtype.type → dt.type}
    (h : DType.cast? a.dtype dt = some f) : a.astype? dt = .ok ⟨dt, a.arr.map f⟩ := by
  simp [astype?, h]

theorem astype?_isOk (a : AnyNDArray) (dt : DType) :
    (a.astype? dt).isOk = DType.castable a.dtype dt := by
  rw [← DType.isSome_cast?]
  unfold astype?
  split <;> simp_all [Except.isOk, Except.toBool]

theorem dtype_of_astype?_eq_ok {a b : AnyNDArray} {dt : DType} (h : a.astype? dt = .ok b) :
    b.dtype = dt := by
  unfold astype? at h
  split at h <;> simp at h
  rw [← h]

theorem shape_of_astype?_eq_ok {a b : AnyNDArray} {dt : DType} (h : a.astype? dt = .ok b) :
    b.shape = a.shape := by
  unfold astype? at h
  split at h <;> simp at h
  rw [← h]; rfl

end AnyNDArray

end Numeric
