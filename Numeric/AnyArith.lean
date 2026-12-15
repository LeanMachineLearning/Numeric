/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.Spec.Cast
public import Numeric.NDArray.Broadcast
public import Numeric.Spec.NDArray.Broadcast
import all Numeric.Cast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast

/-!
# Arithmetic on arrays of any data types

`AnyNDArray.add? a b`, `sub?`, `mul?` and `div?` combine arrays of possibly different data types, as
NumPy's `np.add`, `np.subtract`, `np.multiply` and `np.divide`: both arrays are cast to a common data
type, then combined entry by entry after broadcasting.

* The common data type of `add?`, `sub?` and `mul?` is `DType.resultType a.dtype b.dtype`. On
  booleans, `+` is the logical or and `*` the logical and; NumPy rejects `-` on booleans, and so does
  `sub?`. Integer arithmetic wraps around.
* `div?` is true division: the common data type is `DType.divResultType a.dtype b.dtype`, which
  replaces booleans and integers by `float64`.
-/

public section

namespace Numeric

namespace DType

/-- The data type of NumPy's true division of arrays of data types `a` and `b`: the promoted type,
or `float64` if it is `bool` or an integer type. -/
@[expose] def divResultType (a b : DType) : DType :=
  match (resultType a b).kind with
  | .bool | .int | .uint => .float64
  | _ => resultType a b

/-- Addition of entries of data type `dt`, as NumPy's `np.add`: the logical or on booleans. -/
@[expose] def add : (dt : DType) → dt.type → dt.type → dt.type
  | .bool => (· || ·)
  | .int8 => (· + ·)
  | .int16 => (· + ·)
  | .int32 => (· + ·)
  | .int64 => (· + ·)
  | .uint8 => (· + ·)
  | .uint16 => (· + ·)
  | .uint32 => (· + ·)
  | .uint64 => (· + ·)
  | .float32 => (· + ·)
  | .float64 => (· + ·)
  | .complex64 => (· + ·)
  | .complex128 => (· + ·)

/-- Subtraction of entries of data type `dt`, as NumPy's `np.subtract`; `none` for booleans. -/
@[expose] def sub? : (dt : DType) → Option (dt.type → dt.type → dt.type)
  | .bool => none
  | .int8 => some (· - ·)
  | .int16 => some (· - ·)
  | .int32 => some (· - ·)
  | .int64 => some (· - ·)
  | .uint8 => some (· - ·)
  | .uint16 => some (· - ·)
  | .uint32 => some (· - ·)
  | .uint64 => some (· - ·)
  | .float32 => some (· - ·)
  | .float64 => some (· - ·)
  | .complex64 => some (· - ·)
  | .complex128 => some (· - ·)

/-- Multiplication of entries of data type `dt`, as NumPy's `np.multiply`: the logical and on
booleans. -/
@[expose] def mul : (dt : DType) → dt.type → dt.type → dt.type
  | .bool => (· && ·)
  | .int8 => (· * ·)
  | .int16 => (· * ·)
  | .int32 => (· * ·)
  | .int64 => (· * ·)
  | .uint8 => (· * ·)
  | .uint16 => (· * ·)
  | .uint32 => (· * ·)
  | .uint64 => (· * ·)
  | .float32 => (· * ·)
  | .float64 => (· * ·)
  | .complex64 => (· * ·)
  | .complex128 => (· * ·)

/-- Division of entries of a floating-point or complex data type `dt`; `none` for the other types,
which `AnyNDArray.div?` never divides in. -/
@[expose] def div? : (dt : DType) → Option (dt.type → dt.type → dt.type)
  | .float32 => some (· / ·)
  | .float64 => some (· / ·)
  | .complex64 => some (· / ·)
  | .complex128 => some (· / ·)
  | _ => none

end DType

namespace AnyNDArray

/-- Casts `a` and `b` to the data type `dt` and combines them entry by entry with `f`, after
broadcasting them to their common shape; fails if a cast is not allowed or the shapes do not
broadcast together. -/
def zipWithCast? (dt : DType) (f : dt.type → dt.type → dt.type) (a b : AnyNDArray) :
    Except String AnyNDArray :=
  match DType.cast? a.dtype dt, DType.cast? b.dtype dt with
  | some ca, some cb =>
    match NDArray.zipWith? (fun x y => f (ca x) (cb y)) a.arr b.arr with
    | some c => .ok ⟨dt, c⟩
    | none => .error s!"shapes {a.shape} and {b.shape} do not broadcast together"
  | _, _ => .error s!"cannot cast {a.dtype} and {b.dtype} to {dt}"

/-- Addition with promotion and broadcasting, as NumPy's `np.add`. -/
def add? (a b : AnyNDArray) : Except String AnyNDArray :=
  zipWithCast? _ (DType.resultType a.dtype b.dtype).add a b

/-- Subtraction with promotion and broadcasting, as NumPy's `np.subtract`. Fails on two boolean
arrays, as NumPy. -/
def sub? (a b : AnyNDArray) : Except String AnyNDArray :=
  match (DType.resultType a.dtype b.dtype).sub? with
  | some f => zipWithCast? _ f a b
  | none => .error "numpy boolean subtract, the `-` operator, is not supported"

/-- Multiplication with promotion and broadcasting, as NumPy's `np.multiply`. -/
def mul? (a b : AnyNDArray) : Except String AnyNDArray :=
  zipWithCast? _ (DType.resultType a.dtype b.dtype).mul a b

/-- True division with promotion and broadcasting, as NumPy's `np.divide`: booleans and integers are
divided as `float64`s. -/
def div? (a b : AnyNDArray) : Except String AnyNDArray :=
  match (DType.divResultType a.dtype b.dtype).div? with
  | some f => zipWithCast? _ f a b
  | none => .error "unreachable: true division in an integer type"

/-- The result, or a panic with the error message. -/
def getOrPanic : Except String AnyNDArray → AnyNDArray
  | .ok a => a
  | .error e => panic! e

/-- Addition with promotion and broadcasting, as NumPy's `np.add`. Panics if the shapes do not
broadcast together. -/
def add! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.add? b)

/-- Subtraction with promotion and broadcasting, as NumPy's `np.subtract`. Panics on two boolean
arrays, or if the shapes do not broadcast together. -/
def sub! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.sub? b)

/-- Multiplication with promotion and broadcasting, as NumPy's `np.multiply`. Panics if the shapes
do not broadcast together. -/
def mul! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.mul? b)

/-- True division with promotion and broadcasting, as NumPy's `np.divide`. Panics if the shapes do
not broadcast together. -/
def div! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.div? b)

instance : Add AnyNDArray := ⟨add!⟩
instance : Sub AnyNDArray := ⟨sub!⟩
instance : Mul AnyNDArray := ⟨mul!⟩
instance : Div AnyNDArray := ⟨div!⟩

end AnyNDArray

end Numeric
