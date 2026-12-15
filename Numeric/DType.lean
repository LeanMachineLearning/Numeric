/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic

/-!
# Data types

`DType` lists the data types of the array API standard that Numeric supports, with the Lean type of
their entries (`DType.type`) and their encoding as little-endian bytes. `AnyNDArray` is an array whose
data type is known only when the program runs, as the arrays read from `.npy` files. `HasDType α`
converts between `NDArray α` and `AnyNDArray`.
-/

@[expose] public section

namespace Numeric

/-- The data types of the array API standard supported by Numeric. -/
inductive DType where
  | bool
  | int8 | int16 | int32 | int64
  | uint8 | uint16 | uint32 | uint64
  | float32 | float64
deriving Repr, DecidableEq, Inhabited

namespace DType

/-- The Lean type of the entries of an array of data type `dt`. -/
@[reducible] def type : DType → Type
  | .bool => Bool
  | .int8 => Int8
  | .int16 => Int16
  | .int32 => Int32
  | .int64 => Int64
  | .uint8 => UInt8
  | .uint16 => UInt16
  | .uint32 => UInt32
  | .uint64 => UInt64
  | .float32 => Float32
  | .float64 => Float

instance instStorage : (dt : DType) → Storage dt.type
  | .bool => inferInstanceAs (Storage Bool)
  | .int8 => inferInstanceAs (Storage Int8)
  | .int16 => inferInstanceAs (Storage Int16)
  | .int32 => inferInstanceAs (Storage Int32)
  | .int64 => inferInstanceAs (Storage Int64)
  | .uint8 => inferInstanceAs (Storage UInt8)
  | .uint16 => inferInstanceAs (Storage UInt16)
  | .uint32 => inferInstanceAs (Storage UInt32)
  | .uint64 => inferInstanceAs (Storage UInt64)
  | .float32 => inferInstanceAs (Storage Float32)
  | .float64 => inferInstanceAs (Storage Float)

/-- The array API name of the data type. -/
def name : DType → String
  | .bool => "bool"
  | .int8 => "int8"
  | .int16 => "int16"
  | .int32 => "int32"
  | .int64 => "int64"
  | .uint8 => "uint8"
  | .uint16 => "uint16"
  | .uint32 => "uint32"
  | .uint64 => "uint64"
  | .float32 => "float32"
  | .float64 => "float64"

instance : ToString DType := ⟨name⟩

/-- The number of bytes of an entry. -/
def itemsize : DType → Nat
  | .bool | .int8 | .uint8 => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .int64 | .uint64 | .float64 => 8

/-- The type code of NumPy's array protocol, without the byte order: `b1`, `i8`, `f4`, … -/
def typecode : DType → String
  | .bool => "b1"
  | .int8 => "i1"
  | .int16 => "i2"
  | .int32 => "i4"
  | .int64 => "i8"
  | .uint8 => "u1"
  | .uint16 => "u2"
  | .uint32 => "u4"
  | .uint64 => "u8"
  | .float32 => "f4"
  | .float64 => "f8"

/-- The data type of a type code of NumPy's array protocol. -/
def ofTypecode? (code : String) : Option DType :=
  [DType.bool, .int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64, .float32, .float64].find?
    (·.typecode == code)

/-- NumPy's description of the data type, little-endian: `|b1`, `<i8`, `<f4`, … -/
def descr (dt : DType) : String :=
  (if dt.itemsize = 1 then "|" else "<") ++ dt.typecode

/-- The bits of an entry, zero-extended to 64 bits. -/
def toBits : (dt : DType) → dt.type → UInt64
  | .bool, b => if b then 1 else 0
  | .int8, x => x.toUInt8.toUInt64
  | .int16, x => x.toUInt16.toUInt64
  | .int32, x => x.toUInt32.toUInt64
  | .int64, x => x.toUInt64
  | .uint8, x => x.toUInt64
  | .uint16, x => x.toUInt64
  | .uint32, x => x.toUInt64
  | .uint64, x => x
  | .float32, x => x.toBits.toUInt64
  | .float64, x => x.toBits

/-- The entry with the given bits, in the low `8 * itemsize` bits. -/
def ofBits : (dt : DType) → UInt64 → dt.type
  | .bool, b => b != 0
  | .int8, b => b.toUInt8.toInt8
  | .int16, b => b.toUInt16.toInt16
  | .int32, b => b.toUInt32.toInt32
  | .int64, b => b.toInt64
  | .uint8, b => b.toUInt8
  | .uint16, b => b.toUInt16
  | .uint32, b => b.toUInt32
  | .uint64, b => b
  | .float32, b => Float32.ofBits b.toUInt32
  | .float64, b => Float.ofBits b

end DType

/-- An array whose data type is known only when the program runs. -/
structure AnyNDArray where
  dtype : DType
  arr : NDArray dtype.type

namespace AnyNDArray

/-- The shape of the array. -/
def shape (a : AnyNDArray) : Shape := a.arr.shape

end AnyNDArray

/-- The types of entries with a data type: conversions between `NDArray α` and `AnyNDArray`. -/
class HasDType (α : Type) [Storage α] where
  dtype : DType
  toAny : NDArray α → AnyNDArray
  ofAny? : AnyNDArray → Option (NDArray α)

instance : HasDType Bool := ⟨.bool, (⟨.bool, ·⟩), fun | ⟨.bool, a⟩ => some a | _ => none⟩
instance : HasDType Int8 := ⟨.int8, (⟨.int8, ·⟩), fun | ⟨.int8, a⟩ => some a | _ => none⟩
instance : HasDType Int16 := ⟨.int16, (⟨.int16, ·⟩), fun | ⟨.int16, a⟩ => some a | _ => none⟩
instance : HasDType Int32 := ⟨.int32, (⟨.int32, ·⟩), fun | ⟨.int32, a⟩ => some a | _ => none⟩
instance : HasDType Int64 := ⟨.int64, (⟨.int64, ·⟩), fun | ⟨.int64, a⟩ => some a | _ => none⟩
instance : HasDType UInt8 := ⟨.uint8, (⟨.uint8, ·⟩), fun | ⟨.uint8, a⟩ => some a | _ => none⟩
instance : HasDType UInt16 := ⟨.uint16, (⟨.uint16, ·⟩), fun | ⟨.uint16, a⟩ => some a | _ => none⟩
instance : HasDType UInt32 := ⟨.uint32, (⟨.uint32, ·⟩), fun | ⟨.uint32, a⟩ => some a | _ => none⟩
instance : HasDType UInt64 := ⟨.uint64, (⟨.uint64, ·⟩), fun | ⟨.uint64, a⟩ => some a | _ => none⟩
instance : HasDType Float32 := ⟨.float32, (⟨.float32, ·⟩), fun | ⟨.float32, a⟩ => some a | _ => none⟩
instance : HasDType Float := ⟨.float64, (⟨.float64, ·⟩), fun | ⟨.float64, a⟩ => some a | _ => none⟩

end Numeric
