/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith
public import Numeric.Properties.AnyArith
public import Numeric.NDArray.Statistics
public import Numeric.Properties.NDArray.Statistics
public import Numeric.NDArray.Sum
public import Numeric.Properties.NDArray.Sum

/-!
# Data types of the sums and products of arrays of any data type

The definitions that `Numeric.AnyReduce` and its code (`Numeric.AnyReduce.Impl`) share: NumPy's
default data type of sums and products (`DType.sumType`), the parameters of the pairwise sums and the
neutral elements of each data type (`DType.pairwiseSumOps`, `DType.zero`, `DType.one`), and the
results and error messages of the functions on arrays of any data type (`AnyNDArray.okOr`, …).
-/

public section

namespace Numeric

/-! ### Data types -/

namespace DType

/-- NumPy's default data type of the sums and products of arrays of data type `dt` (and of their
cumulative versions): `int64` for `bool` and the signed integer types of at most 32 bits, `uint64`
for the unsigned integer types of at most 32 bits, and `dt` itself otherwise. -/
@[expose] def sumType : DType → DType
  | .bool | .int8 | .int16 | .int32 | .int64 => .int64
  | .uint8 | .uint16 | .uint32 | .uint64 => .uint64
  | dt => dt

/-- NumPy's parameters of the pairwise sums of entries of data type `dt` (`PairwiseSumOps`). The sums
of booleans are disjunctions, whose order does not matter. -/
@[expose, instance_reducible] def pairwiseSumOps : (dt : DType) → PairwiseSumOps dt.type
  | .bool => ⟨false, 8, by decide⟩
  | .int8 => inferInstanceAs (PairwiseSumOps Int8)
  | .int16 => inferInstanceAs (PairwiseSumOps Int16)
  | .int32 => inferInstanceAs (PairwiseSumOps Int32)
  | .int64 => inferInstanceAs (PairwiseSumOps Int64)
  | .uint8 => inferInstanceAs (PairwiseSumOps UInt8)
  | .uint16 => inferInstanceAs (PairwiseSumOps UInt16)
  | .uint32 => inferInstanceAs (PairwiseSumOps UInt32)
  | .uint64 => inferInstanceAs (PairwiseSumOps UInt64)
  | .float32 => inferInstanceAs (PairwiseSumOps Float32)
  | .float64 => inferInstanceAs (PairwiseSumOps Float)
  | .complex64 => inferInstanceAs (PairwiseSumOps Complex64)
  | .complex128 => inferInstanceAs (PairwiseSumOps Complex128)

/-- The zero of the data type `dt`: `false` for booleans. -/
@[expose] def zero : (dt : DType) → dt.type
  | .bool => false
  | .int8 => (0 : Int8)
  | .int16 => (0 : Int16)
  | .int32 => (0 : Int32)
  | .int64 => (0 : Int64)
  | .uint8 => (0 : UInt8)
  | .uint16 => (0 : UInt16)
  | .uint32 => (0 : UInt32)
  | .uint64 => (0 : UInt64)
  | .float32 => (0 : Float32)
  | .float64 => (0 : Float)
  | .complex64 => (0 : Complex64)
  | .complex128 => (0 : Complex128)

/-- The one of the data type `dt`: `true` for booleans. -/
@[expose] def one : (dt : DType) → dt.type
  | .bool => true
  | .int8 => (1 : Int8)
  | .int16 => (1 : Int16)
  | .int32 => (1 : Int32)
  | .int64 => (1 : Int64)
  | .uint8 => (1 : UInt8)
  | .uint16 => (1 : UInt16)
  | .uint32 => (1 : UInt32)
  | .uint64 => (1 : UInt64)
  | .float32 => (1 : Float32)
  | .float64 => (1 : Float)
  | .complex64 => (1 : Complex64)
  | .complex128 => (1 : Complex128)

end DType

namespace AnyNDArray

/-- The array of data type `dt` of a successful typed operation, or the error `msg`. -/
@[inline] def okOr (dt : DType) (r : Option (NDArray dt.type)) (msg : String) :
    Except String AnyNDArray :=
  match r with
  | some r => .ok ⟨dt, r⟩
  | none => .error msg

/-- The error message of a cast that `astype` rejects. -/
def castError (src dst : DType) : String :=
  s!"cannot cast {src} to {dst}: complex numbers cast only to complex types and bool"

/-- The error message of invalid reduction axes. -/
def axesError (axis : Option (List Int)) (ndim : Nat) : String :=
  s!"invalid axes {axis} for an array with {ndim} axes"

/-- The error message of an invalid axis of a cumulative operation. -/
def axisError (axis : Option Int) (ndim : Nat) : String :=
  s!"invalid axis {axis} for a cumulative operation on an array with {ndim} axes"

end AnyNDArray

end Numeric
