/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic
public import Numeric.Properties.NDArray.Basic
public import Numeric.Complex
public import Numeric.Properties.Complex

/-!
# Data types

`DType` lists the data types of the array API standard, with the Lean type of their entries
(`DType.type`) and their encoding in NumPy's binary formats. `AnyNDArray` is an array whose
data type is known only when the program runs, as the arrays read from `.npy` files. `HasDType α`
converts between `NDArray α` and `AnyNDArray`.
-/

@[expose] public section

namespace Numeric

/-- The data types of the array API standard. -/
inductive DType where
  | bool
  | int8 | int16 | int32 | int64
  | uint8 | uint16 | uint32 | uint64
  | float32 | float64
  | complex64 | complex128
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
  | .complex64 => Complex64
  | .complex128 => Complex128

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
  | .complex64 => inferInstanceAs (Storage Complex64)
  | .complex128 => inferInstanceAs (Storage Complex128)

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
  | .complex64 => "complex64"
  | .complex128 => "complex128"

/-- All the data types, in the order of their declaration. -/
def all : List DType :=
  [.bool, .int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64, .float32, .float64,
    .complex64, .complex128]

/-- The data type with the given array API name. -/
def ofName? (s : String) : Option DType := all.find? (·.name == s)

instance : ToString DType := ⟨name⟩

/-- The number of bytes of an entry. -/
def itemsize : DType → Nat
  | .bool | .int8 | .uint8 => 1
  | .int16 | .uint16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .int64 | .uint64 | .float64 | .complex64 => 8
  | .complex128 => 16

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
  | .complex64 => "c8"
  | .complex128 => "c16"

/-- The data type of a type code of NumPy's array protocol. -/
def ofTypecode? (code : String) : Option DType := all.find? (·.typecode == code)

/-- NumPy's description of the data type, little-endian: `|b1`, `<i8`, `<f4`, … -/
def descr (dt : DType) : String :=
  (if dt.itemsize = 1 then "|" else "<") ++ dt.typecode

/-- The number of words of an entry in NumPy's binary formats: two for a complex entry (its real
part, then its imaginary part), one for the other data types. The byte order of a file applies to
each word. -/
def words : DType → Nat
  | .complex64 | .complex128 => 2
  | _ => 1

/-- The number of bytes of a word of an entry. -/
def wordSize (dt : DType) : Nat := dt.itemsize / dt.words

/-- The bits of the word `k` of an entry, zero-extended to 64 bits. -/
def toBits : (dt : DType) → dt.type → Nat → UInt64
  | .bool, b, _ => if b then 1 else 0
  | .int8, x, _ => x.toUInt8.toUInt64
  | .int16, x, _ => x.toUInt16.toUInt64
  | .int32, x, _ => x.toUInt32.toUInt64
  | .int64, x, _ => x.toUInt64
  | .uint8, x, _ => x.toUInt64
  | .uint16, x, _ => x.toUInt64
  | .uint32, x, _ => x.toUInt64
  | .uint64, x, _ => x
  | .float32, x, _ => x.toBits.toUInt64
  | .float64, x, _ => x.toBits
  | .complex64, z, k => (if k = 0 then z.re else z.im).toBits.toUInt64
  | .complex128, z, k => (if k = 0 then z.re else z.im).toBits

/-- The entry whose word `k` has the bits `w k`, in its low `8 * wordSize` bits. -/
def ofBits : (dt : DType) → (Nat → UInt64) → dt.type
  | .bool, w => w 0 != 0
  | .int8, w => (w 0).toUInt8.toInt8
  | .int16, w => (w 0).toUInt16.toInt16
  | .int32, w => (w 0).toUInt32.toInt32
  | .int64, w => (w 0).toInt64
  | .uint8, w => (w 0).toUInt8
  | .uint16, w => (w 0).toUInt16
  | .uint32, w => (w 0).toUInt32
  | .uint64, w => w 0
  | .float32, w => Float32.ofBits (w 0).toUInt32
  | .float64, w => Float.ofBits (w 0)
  | .complex64, w => ⟨Float32.ofBits (w 0).toUInt32, Float32.ofBits (w 1).toUInt32⟩
  | .complex128, w => ⟨Float.ofBits (w 0), Float.ofBits (w 1)⟩

/-- A kind of data types, as the array API's `isdtype` takes them: a named kind (`'bool'`,
`'signed integer'`, `'unsigned integer'`, `'integral'`, `'real floating'`, `'complex floating'`,
`'numeric'`) or a data type. -/
inductive KindArg where
  | bool | signedInteger | unsignedInteger | integral | realFloating | complexFloating | numeric
  | dtype (dt : DType)
deriving Repr, DecidableEq, Inhabited

/-- Whether the data type `dt` is of the kind `k`. -/
def KindArg.contains : KindArg → DType → Bool
  | .bool, dt => dt == .bool
  | .signedInteger, dt => [DType.int8, .int16, .int32, .int64].contains dt
  | .unsignedInteger, dt => [DType.uint8, .uint16, .uint32, .uint64].contains dt
  | .integral, dt =>
    [DType.int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64].contains dt
  | .realFloating, dt => dt == .float32 || dt == .float64
  | .complexFloating, dt => dt == .complex64 || dt == .complex128
  | .numeric, dt => dt != .bool
  | .dtype d, dt => dt == d

/-- The array API's `isdtype(dtype, kind)`: whether `dt` is of one of the kinds `kinds` (a single
kind is the list of one kind). -/
def isdtype (dt : DType) (kinds : List KindArg) : Bool := kinds.any (·.contains dt)

/-- The array API's name of a kind, as `isdtype` takes it. -/
def KindArg.ofName? : String → Option KindArg
  | "bool" => some .bool
  | "signed integer" => some .signedInteger
  | "unsigned integer" => some .unsignedInteger
  | "integral" => some .integral
  | "real floating" => some .realFloating
  | "complex floating" => some .complexFloating
  | "numeric" => some .numeric
  | s => (DType.ofName? s).map .dtype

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
instance : HasDType Complex64 :=
  ⟨.complex64, (⟨.complex64, ·⟩), fun | ⟨.complex64, a⟩ => some a | _ => none⟩
instance : HasDType Complex128 :=
  ⟨.complex128, (⟨.complex128, ·⟩), fun | ⟨.complex128, a⟩ => some a | _ => none⟩

end Numeric
