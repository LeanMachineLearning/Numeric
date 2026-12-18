/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyReduce.Defs

/-!
# Code of the sums and products of arrays of any data type

The twins of the functions of `Numeric.AnyReduce` that accumulate in a data type given when the
program runs: `sumIn?Impl`, `prodIn?Impl`, `cumulativeSumIn?Impl` and `cumulativeProdIn?Impl`. The
specifications cast the entries with `DType.cast?` and reduce them at the type `dt.type`, whose
storage and operations are chosen when the program runs. The twins cast with the typed casts of
`castToD`, then branch on the data type (`dtype_match%`) and reduce the casts with the typed
functions of `NDArray` (`sum?`, `sumMap? id`, `reduceAxesFoldMap? … id`, `cumulative?`), each branch
compiled for its type.
-/

public section

namespace Numeric

namespace AnyNDArray

/-- A typed result as an array of any data type, or the error `msg`. -/
@[inline] def okOrTyped {α : Type} [Storage α] [HasDType α] (r : Option (NDArray α))
    (msg : String) : Except String AnyNDArray :=
  match r with
  | some r => .ok (HasDType.toAny r)
  | none => .error msg

/-- `NDArray.sum?` in the data type `d`, with `DType.add d` (`or` on booleans), compiled for each
data type. -/
def sumTyped (d : DType) (x : NDArray d.type) (axis : Option (List Int)) (keepdims : Bool) :
    Except String AnyNDArray :=
  dtype_match% d [x] with
  | bool =>
    letI : Add Bool := ⟨(· || ·)⟩
    letI : Zero Bool := ⟨false⟩
    letI : PairwiseSumOps Bool := DType.pairwiseSumOps .bool
    okOrTyped (x.sum? axis keepdims) (axesError axis x.ndim)
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    okOrTyped (x.sum? axis keepdims) (axesError axis x.ndim)

/-- `NDArray.sumMap? id` in the data type `d`: the sum of entries already cast to `d`, in NumPy's
order with a cast, compiled for each data type. -/
def sumMapTyped (d : DType) (x : NDArray d.type) (axis : Option (List Int)) (keepdims : Bool) :
    Except String AnyNDArray :=
  dtype_match% d [x] with
  | bool =>
    letI : Add Bool := ⟨(· || ·)⟩
    letI : Zero Bool := ⟨false⟩
    letI : PairwiseSumOps Bool := DType.pairwiseSumOps .bool
    okOrTyped (x.sumMap? id axis keepdims) (axesError axis x.ndim)
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    okOrTyped (x.sumMap? id axis keepdims) (axesError axis x.ndim)

/-- The code of `sumIn?`: the typed sum of `a` when it has the data type `dt`, and otherwise the
typed sum of its typed cast. -/
def sumIn?Impl (dt : DType) (a : AnyNDArray) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Except String AnyNDArray :=
  if h : a.dtype = dt then sumTyped dt (h ▸ a.arr) axis keepdims
  else
    match castToD dt a with
    | some x => sumMapTyped dt x axis keepdims
    | none => .error (castError a.dtype dt)

/-- `NDArray.reduceAxesFoldMap? (DType.mul d) (DType.one d) id` (the product) in the data type `d`,
compiled for each data type. -/
def prodTyped (d : DType) (x : NDArray d.type) (axis : Option (List Int)) (keepdims : Bool) :
    Except String AnyNDArray :=
  dtype_match% d [x] with
  | bool => okOrTyped (x.reduceAxesFoldMap? (· && ·) true id axis keepdims) (axesError axis x.ndim)
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    okOrTyped (x.reduceAxesFoldMap? (· * ·) 1 id axis keepdims) (axesError axis x.ndim)

/-- The code of `prodIn?`: the typed product of the typed cast of `a`. -/
def prodIn?Impl (dt : DType) (a : AnyNDArray) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Except String AnyNDArray :=
  match castToD dt a with
  | some x => prodTyped dt x axis keepdims
  | none => .error (castError a.dtype dt)

/-- `NDArray.cumulative? (DType.add d) (DType.zero d)` (the cumulative sum) in the data type `d`,
compiled for each data type. -/
def cumulativeSumTyped (d : DType) (x : NDArray d.type) (axis : Option Int)
    (includeInitial : Bool) : Except String AnyNDArray :=
  dtype_match% d [x] with
  | bool => okOrTyped (x.cumulative? (· || ·) false axis includeInitial) (axisError axis x.ndim)
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    okOrTyped (x.cumulative? (· + ·) 0 axis includeInitial) (axisError axis x.ndim)

/-- The code of `cumulativeSumIn?`: the typed cumulative sum of the typed cast of `a`. -/
def cumulativeSumIn?Impl (dt : DType) (a : AnyNDArray) (axis : Option Int := none)
    (includeInitial : Bool := false) : Except String AnyNDArray :=
  match castToD dt a with
  | some x => cumulativeSumTyped dt x axis includeInitial
  | none => .error (castError a.dtype dt)

/-- `NDArray.cumulative? (DType.mul d) (DType.one d)` (the cumulative product) in the data type `d`,
compiled for each data type. -/
def cumulativeProdTyped (d : DType) (x : NDArray d.type) (axis : Option Int)
    (includeInitial : Bool) : Except String AnyNDArray :=
  dtype_match% d [x] with
  | bool => okOrTyped (x.cumulative? (· && ·) true axis includeInitial) (axisError axis x.ndim)
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    okOrTyped (x.cumulative? (· * ·) 1 axis includeInitial) (axisError axis x.ndim)

/-- The code of `cumulativeProdIn?`: the typed cumulative product of the typed cast of `a`. -/
def cumulativeProdIn?Impl (dt : DType) (a : AnyNDArray) (axis : Option Int := none)
    (includeInitial : Bool := false) : Except String AnyNDArray :=
  match castToD dt a with
  | some x => cumulativeProdTyped dt x axis includeInitial
  | none => .error (castError a.dtype dt)

end AnyNDArray

end Numeric
