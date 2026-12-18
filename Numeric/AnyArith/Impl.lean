/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith.Defs
public import Numeric.AnyCast
public import Numeric.NDArray.Broadcast

/-!
# Code of the arithmetic on arrays of any data types

The twins of the functions of `Numeric.AnyArith`, where the `@[csimp]` theorems substitute them.

A specification such as `AnyNDArray.add?` casts its arguments with `DType.cast?` and combines them
with `NDArray.zipWith?` at the type `dt.type` of the result's data type, whose storage and operation
are chosen when the program runs: compiled once for every data type, it boxes each entry and calls
the operation indirectly. Each twin casts the arguments to the data type of the result with the
typed casts of `castToD` (`withCast`), then branches on that data type (`dtype_match%`), and combines
the casts with `zipTyped` at the Lean type of the data type, with the operation of that type: each
branch compiles for its type. `zipTyped` broadcasts the arrays when their shapes differ, then
combines them with `zipWithSameShape`; its broadcasting code depends on the type of the entries
only, so that the branches of all the functions share it.

The branches that the twins never reach (`others`) return an error; the `@[csimp]` theorems prove
that the twins compute the specifications.
-/

public section

namespace Numeric

namespace DType

/-- Whether every entry of the data type `d` is the value of an `Int64`: `bool` and the integer types
other than `uint64`. -/
def fitsInt64 : DType → Bool
  | .bool | .int8 | .int16 | .int32 | .int64 | .uint8 | .uint16 | .uint32 => true
  | _ => false

/-- Whether every entry of the data type `d` is the value of a `UInt64`: `bool` and the unsigned
integer types. -/
def fitsUInt64 : DType → Bool
  | .bool | .uint8 | .uint16 | .uint32 | .uint64 => true
  | _ => false

end DType

namespace AnyNDArray

/-! ### Typed loops -/

/-- Combines `x` and `y` entry by entry with `f`, after broadcasting them to their common shape, and
makes the result an array of any data type with `wrap`; fails if the shapes do not broadcast
together. Called at a Lean type `α` (`Float`, `Int8`, …), it compiles for it. When `y` has a single
entry, as a 0-dimensional operand, `x` is mapped with it, without broadcasting `y`. -/
@[specialize] def zipTyped {α γ : Type} [Storage α] [Storage γ] (f : α → α → γ)
    (wrap : NDArray γ → AnyNDArray) (x y : NDArray α) : Except String AnyNDArray :=
  match h : broadcastShapes x.shape y.shape with
  | some r =>
    if hy : x.shape = r ∧ y.shape.size = 1 then
      let c := y.toArray[0]'(by rw [NDArray.size_toArray, hy.2]; exact Nat.zero_lt_one)
      .ok (wrap (x.map fun u => f u c))
    else
      .ok (wrap (NDArray.zipWithSameShape f
        (x.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1)
        (y.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2)
        (by rw [NDArray.shape_broadcastIfNeeded, NDArray.shape_broadcastIfNeeded])))
  | none => .error s!"shapes {x.shape} and {y.shape} do not broadcast together"

/-- Casts `a` and `b` to the data type `d` with the typed casts of `castToD`, and runs `k` on the
casts; fails if a cast is not allowed. -/
@[inline] def withCast (d : DType) (a b : AnyNDArray)
    (k : NDArray d.type → NDArray d.type → Except String AnyNDArray) : Except String AnyNDArray :=
  match castToD d a, castToD d b with
  | some x, some y => k x y
  | _, _ => .error s!"cannot cast {a.dtype} and {b.dtype} to {d}"

/-- `x || y`, computed on the bits of the booleans, without a branch (`boolOr_eq`): on random
booleans, a branch is mispredicted half of the time. -/
@[inline] def boolOr (x y : Bool) : Bool := (x.toUInt8 ||| y.toUInt8) != 0

/-- `x && y`, computed on the bits of the booleans, without a branch (`boolAnd_eq`). -/
@[inline] def boolAnd (x y : Bool) : Bool := (x.toUInt8 &&& y.toUInt8) != 0

/-- The error of a function with no loop for the data types `a` and `b` (`DType.noLoop`). -/
def noLoopError (name : String) (a b : DType) : Except String AnyNDArray :=
  .error s!"ufunc '{name}' not supported for the input types {a} and {b}"

/-! ### Addition, subtraction, multiplication and division -/

/-- `DType.add d` on arrays of data type `d`, compiled for each data type. -/
def addTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool => zipTyped boolOr HasDType.toAny x y
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    zipTyped (· + ·) HasDType.toAny x y

/-- The code of `add?`. -/
def add?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast (DType.resultType a.dtype b.dtype) a b (addTyped _)

/-- `DType.sub? d` on arrays of data type `d`, compiled for each data type other than `bool`. -/
def subTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    zipTyped (· - ·) HasDType.toAny x y
  | others => .error "unreachable: subtraction of booleans"

/-- The code of `sub?`. -/
def sub?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.resultType a.dtype b.dtype
  match d.sub? with
  | some _ => withCast d a b (subTyped d)
  | none => .error "numpy boolean subtract, the `-` operator, is not supported"

/-- `DType.mul d` on arrays of data type `d`, compiled for each data type. -/
def mulTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool => zipTyped boolAnd HasDType.toAny x y
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 complex64 complex128 =>
    zipTyped (· * ·) HasDType.toAny x y

/-- The code of `mul?`. -/
def mul?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast (DType.resultType a.dtype b.dtype) a b (mulTyped _)

/-- `DType.div? d` on arrays of a floating-point or complex data type `d`, compiled for each. -/
def divTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | float32 float64 complex64 complex128 => zipTyped (· / ·) HasDType.toAny x y
  | others => .error "unreachable: true division in an integer type"

/-- The code of `div?`. -/
def div?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.divResultType a.dtype b.dtype
  match d.div? with
  | some _ => withCast d a b (divTyped d)
  | none => .error "unreachable: true division in an integer type"

/-! ### The other binary functions -/

/-- `NumOps.floorDivide` on arrays of data type `d`, compiled for each integer and floating-point
data type. -/
def floorDivideTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 =>
    zipTyped NumOps.floorDivide HasDType.toAny x y
  | others => .error "unreachable: floor_divide without NumOps"

/-- The code of `floorDivide?`. -/
def floorDivide?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.noBoolResultType a.dtype b.dtype
  match d.numOps? with
  | some _ => withCast d a b (floorDivideTyped d)
  | none => noLoopError "floor_divide" a.dtype b.dtype

/-- `NumOps.remainder` on arrays of data type `d`, compiled for each integer and floating-point
data type. -/
def remainderTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 =>
    zipTyped NumOps.remainder HasDType.toAny x y
  | others => .error "unreachable: remainder without NumOps"

/-- The code of `remainder?`. -/
def remainder?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.noBoolResultType a.dtype b.dtype
  match d.numOps? with
  | some _ => withCast d a b (remainderTyped d)
  | none => noLoopError "remainder" a.dtype b.dtype

/-- `DType.pow? d` on arrays of data type `d`, compiled for each data type other than `bool`. -/
def powTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 =>
    zipTyped NumOps.pow HasDType.toAny x y
  | complex64 complex128 => zipTyped Complex.pow HasDType.toAny x y
  | others => .error "unreachable: power of booleans"

/-- Whether an entry of `b` is a negative integer, read with a loop compiled for its data type: the
test of `negativeIntPower` (`false` for the data types that are not signed integers). -/
def anyNegative (b : AnyNDArray) : Bool :=
  match b with
  | ⟨d, x⟩ =>
    dtype_match% d [x] with
    | int8 int16 int32 int64 => x.toArray.any fun v => decide (v.toInt < 0)
    | others => false

/-- The code of `pow?`. -/
def pow?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.noBoolResultType a.dtype b.dtype
  let r := match d.pow? with
    | some _ => withCast d a b (powTyped d)
    | none => noLoopError "power" a.dtype b.dtype
  match r with
  | .ok c =>
    if c.dtype.kind == .int && 0 < c.shape.size && anyNegative b then
      .error "Integers to negative integer powers are not allowed."
    else .ok c
  | .error e => .error e

/-- `DType.extremum true d` (`maximum`) on arrays of data type `d`, compiled for each data type. -/
def maximumTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 =>
    zipTyped Scalar.maximum HasDType.toAny x y
  | complex64 complex128 => zipTyped Complex.maximum HasDType.toAny x y

/-- The code of `maximum?`. -/
def maximum?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast (DType.resultType a.dtype b.dtype) a b (maximumTyped _)

/-- `DType.extremum false d` (`minimum`) on arrays of data type `d`, compiled for each data type. -/
def minimumTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 =>
    zipTyped Scalar.minimum HasDType.toAny x y
  | complex64 complex128 => zipTyped Complex.minimum HasDType.toAny x y

/-- The code of `minimum?`. -/
def minimum?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast (DType.resultType a.dtype b.dtype) a b (minimumTyped _)

/-- `FloatOps.atan2` on arrays of a floating-point data type `d`, compiled for each. -/
def atan2Typed (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | float32 float64 => zipTyped FloatOps.atan2 HasDType.toAny x y
  | others => .error "unreachable: arctan2 without FloatOps"

/-- The code of `atan2?`. -/
def atan2?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  match DType.floatResultType "arctan2" a.dtype b.dtype with
  | .ok d =>
    match d.floatOps? with
    | some _ => withCast d a b (atan2Typed d)
    | none => noLoopError "arctan2" a.dtype b.dtype
  | .error e => .error e

/-- `FloatOps.hypot` on arrays of a floating-point data type `d`, compiled for each. -/
def hypotTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | float32 float64 => zipTyped FloatOps.hypot HasDType.toAny x y
  | others => .error "unreachable: hypot without FloatOps"

/-- The code of `hypot?`. -/
def hypot?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  match DType.floatResultType "hypot" a.dtype b.dtype with
  | .ok d =>
    match d.floatOps? with
    | some _ => withCast d a b (hypotTyped d)
    | none => noLoopError "hypot" a.dtype b.dtype
  | .error e => .error e

/-- `FloatOps.copysign` on arrays of a floating-point data type `d`, compiled for each. -/
def copysignTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | float32 float64 => zipTyped FloatOps.copysign HasDType.toAny x y
  | others => .error "unreachable: copysign without FloatOps"

/-- The code of `copysign?`. -/
def copysign?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  match DType.floatResultType "copysign" a.dtype b.dtype with
  | .ok d =>
    match d.floatOps? with
    | some _ => withCast d a b (copysignTyped d)
    | none => noLoopError "copysign" a.dtype b.dtype
  | .error e => .error e

/-- `FloatOps.nextafter` on arrays of a floating-point data type `d`, compiled for each. -/
def nextafterTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | float32 float64 => zipTyped FloatOps.nextafter HasDType.toAny x y
  | others => .error "unreachable: nextafter without FloatOps"

/-- The code of `nextafter?`. -/
def nextafter?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  match DType.floatResultType "nextafter" a.dtype b.dtype with
  | .ok d =>
    match d.floatOps? with
    | some _ => withCast d a b (nextafterTyped d)
    | none => noLoopError "nextafter" a.dtype b.dtype
  | .error e => .error e

/-- `FloatOps.logaddexp` on arrays of a floating-point data type `d`, compiled for each. -/
def logaddexpTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | float32 float64 => zipTyped FloatOps.logaddexp HasDType.toAny x y
  | others => .error "unreachable: logaddexp without FloatOps"

/-- The code of `logaddexp?`. -/
def logaddexp?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  match DType.floatResultType "logaddexp" a.dtype b.dtype with
  | .ok d =>
    match d.floatOps? with
    | some _ => withCast d a b (logaddexpTyped d)
    | none => noLoopError "logaddexp" a.dtype b.dtype
  | .error e => .error e

/-! ### Comparisons -/

/-- The comparison `op` (`DType.Comparison.eval`) on arrays of data type `d`, compiled for each data
type in which `compare?Impl` compares: `int64`, `uint64`, and the floating-point and complex types. -/
def compareTyped (op : DType.Comparison) (d : DType) (x y : NDArray d.type) :
    Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int64 uint64 float32 float64 complex64 complex128 =>
    match op with
    | .equal => zipTyped (fun u v => u == v) HasDType.toAny x y
    | .notEqual => zipTyped (fun u v => u != v) HasDType.toAny x y
    | .less => zipTyped (fun u v => decide (u < v)) HasDType.toAny x y
    | .lessEqual => zipTyped (fun u v => decide (u ≤ v)) HasDType.toAny x y
    | .greater => zipTyped (fun u v => decide (u > v)) HasDType.toAny x y
    | .greaterEqual => zipTyped (fun u v => decide (u ≥ v)) HasDType.toAny x y
  | others => .error "unreachable: comparison in a data type other than a 64-bit or a floating one"

/-- The code of `compare?`. NumPy compares booleans and integers exactly: as `Int64`s when all their
values are, as `UInt64`s when they are unsigned, and otherwise (`uint64` with a signed type) as
integers, by the code of the specification. The other data types are compared in the promoted
type. -/
def compare?Impl (op : DType.Comparison) (a b : AnyNDArray) : Except String AnyNDArray :=
  if a.dtype.fitsInt64 && b.dtype.fitsInt64 then withCast .int64 a b (compareTyped op .int64)
  else if a.dtype.fitsUInt64 && b.dtype.fitsUInt64 then
    withCast .uint64 a b (compareTyped op .uint64)
  else if (a.dtype.toInt?).isSome && (b.dtype.toInt?).isSome then
    match DType.compareLoop op a.dtype b.dtype with
    | .error e => .error e
    | .ok ⟨out, f⟩ =>
      match NDArray.zipWith? f a.arr b.arr with
      | some c => .ok ⟨out, c⟩
      | none => .error s!"shapes {a.shape} and {b.shape} do not broadcast together"
  else withCast (DType.resultType a.dtype b.dtype) a b (compareTyped op _)

/-! ### Bitwise and logical functions -/

/-- `BitOps.bitwiseAnd` on arrays of data type `d`, compiled for `bool` and each integer type. -/
def bitwiseAndTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool => zipTyped boolAnd HasDType.toAny x y
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 =>
    zipTyped BitOps.bitwiseAnd HasDType.toAny x y
  | others => .error "unreachable: bitwise_and without BitOps"

/-- The code of `bitwiseAnd?`. -/
def bitwiseAnd?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.resultType a.dtype b.dtype
  match d.bitOps? with
  | some _ => withCast d a b (bitwiseAndTyped d)
  | none => noLoopError "bitwise_and" a.dtype b.dtype

/-- `BitOps.bitwiseOr` on arrays of data type `d`, compiled for `bool` and each integer type. -/
def bitwiseOrTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool => zipTyped boolOr HasDType.toAny x y
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 =>
    zipTyped BitOps.bitwiseOr HasDType.toAny x y
  | others => .error "unreachable: bitwise_or without BitOps"

/-- The code of `bitwiseOr?`. -/
def bitwiseOr?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.resultType a.dtype b.dtype
  match d.bitOps? with
  | some _ => withCast d a b (bitwiseOrTyped d)
  | none => noLoopError "bitwise_or" a.dtype b.dtype

/-- `BitOps.bitwiseXor` on arrays of data type `d`, compiled for `bool` and each integer type. -/
def bitwiseXorTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | bool int8 int16 int32 int64 uint8 uint16 uint32 uint64 =>
    zipTyped BitOps.bitwiseXor HasDType.toAny x y
  | others => .error "unreachable: bitwise_xor without BitOps"

/-- The code of `bitwiseXor?`. -/
def bitwiseXor?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.resultType a.dtype b.dtype
  match d.bitOps? with
  | some _ => withCast d a b (bitwiseXorTyped d)
  | none => noLoopError "bitwise_xor" a.dtype b.dtype

/-- `ShiftOps.leftShift` on arrays of data type `d`, compiled for each integer type. -/
def leftShiftTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 =>
    zipTyped ShiftOps.leftShift HasDType.toAny x y
  | others => .error "unreachable: left_shift without ShiftOps"

/-- The code of `bitwiseLeftShift?`. -/
def bitwiseLeftShift?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.noBoolResultType a.dtype b.dtype
  match d.shiftOps? with
  | some _ => withCast d a b (leftShiftTyped d)
  | none => noLoopError "left_shift" a.dtype b.dtype

/-- `ShiftOps.rightShift` on arrays of data type `d`, compiled for each integer type. -/
def rightShiftTyped (d : DType) (x y : NDArray d.type) : Except String AnyNDArray :=
  dtype_match% d [x, y] with
  | int8 int16 int32 int64 uint8 uint16 uint32 uint64 =>
    zipTyped ShiftOps.rightShift HasDType.toAny x y
  | others => .error "unreachable: right_shift without ShiftOps"

/-- The code of `bitwiseRightShift?`. -/
def bitwiseRightShift?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  let d := DType.noBoolResultType a.dtype b.dtype
  match d.shiftOps? with
  | some _ => withCast d a b (rightShiftTyped d)
  | none => noLoopError "right_shift" a.dtype b.dtype

/-- The code of `logicalAnd?`. -/
def logicalAnd?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast .bool a b fun x y =>
    let x : NDArray Bool := x
    let y : NDArray Bool := y
    zipTyped boolAnd HasDType.toAny x y

/-- The code of `logicalOr?`. -/
def logicalOr?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast .bool a b fun x y =>
    let x : NDArray Bool := x
    let y : NDArray Bool := y
    zipTyped boolOr HasDType.toAny x y

/-- The code of `logicalXor?`. -/
def logicalXor?Impl (a b : AnyNDArray) : Except String AnyNDArray :=
  withCast .bool a b fun x y =>
    let x : NDArray Bool := x
    let y : NDArray Bool := y
    zipTyped xor HasDType.toAny x y

end AnyNDArray

end Numeric
