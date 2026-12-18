/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.Properties.Cast
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.Scalar.Complex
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

/-! ### The other binary functions, with NumPy's type resolution -/

namespace DType

/-- The `NumOps` of the integer and floating-point data types. -/
@[expose] def numOps? : (dt : DType) → Option (NumOps dt.type)
  | .int8 => some inferInstance
  | .int16 => some inferInstance
  | .int32 => some inferInstance
  | .int64 => some inferInstance
  | .uint8 => some inferInstance
  | .uint16 => some inferInstance
  | .uint32 => some inferInstance
  | .uint64 => some inferInstance
  | .float32 => some inferInstance
  | .float64 => some inferInstance
  | _ => none

/-- The `FloatOps` of the floating-point data types. -/
@[expose] def floatOps? : (dt : DType) → Option (FloatOps dt.type)
  | .float32 => some inferInstance
  | .float64 => some inferInstance
  | _ => none

/-- The `BitOps` of `bool` and the integer data types. -/
@[expose] def bitOps? : (dt : DType) → Option (BitOps dt.type)
  | .bool => some inferInstance
  | .int8 => some inferInstance
  | .int16 => some inferInstance
  | .int32 => some inferInstance
  | .int64 => some inferInstance
  | .uint8 => some inferInstance
  | .uint16 => some inferInstance
  | .uint32 => some inferInstance
  | .uint64 => some inferInstance
  | _ => none

/-- The `ShiftOps` of the integer data types. -/
@[expose] def shiftOps? : (dt : DType) → Option (ShiftOps dt.type)
  | .int8 => some inferInstance
  | .int16 => some inferInstance
  | .int32 => some inferInstance
  | .int64 => some inferInstance
  | .uint8 => some inferInstance
  | .uint16 => some inferInstance
  | .uint32 => some inferInstance
  | .uint64 => some inferInstance
  | _ => none

/-- The value of an entry of `bool` or of an integer data type, as an integer (`true` is `1`). -/
@[expose] def toInt? : (dt : DType) → Option (dt.type → Int)
  | .bool => some fun b => if b then 1 else 0
  | .int8 => some Int8.toInt
  | .int16 => some Int16.toInt
  | .int32 => some Int32.toInt
  | .int64 => some Int64.toInt
  | .uint8 => some fun x => x.toNat
  | .uint16 => some fun x => x.toNat
  | .uint32 => some fun x => x.toNat
  | .uint64 => some fun x => x.toNat
  | _ => none

/-- NumPy's comparison functions. -/
inductive Comparison where
  | equal | notEqual | less | lessEqual | greater | greaterEqual
deriving Repr, DecidableEq, Inhabited

/-- The comparison on a type with `==`, `<` and `≤`, as `NDArray.equal`, `NDArray.less`, …
compute it. -/
@[expose] def Comparison.eval {α : Type} [BEq α] [LT α] [DecidableLT α] [LE α] [DecidableLE α] :
    Comparison → α → α → Bool
  | .equal, x, y => x == y
  | .notEqual, x, y => x != y
  | .less, x, y => decide (x < y)
  | .lessEqual, x, y => decide (x ≤ y)
  | .greater, x, y => decide (x > y)
  | .greaterEqual, x, y => decide (x ≥ y)

/-- The comparison `op` on entries of data type `dt`: on complex numbers, NumPy's lexicographic
order. -/
@[expose] def compare (op : Comparison) : (dt : DType) → dt.type → dt.type → Bool
  | .bool => op.eval
  | .int8 => op.eval
  | .int16 => op.eval
  | .int32 => op.eval
  | .int64 => op.eval
  | .uint8 => op.eval
  | .uint16 => op.eval
  | .uint32 => op.eval
  | .uint64 => op.eval
  | .float32 => op.eval
  | .float64 => op.eval
  | .complex64 => op.eval
  | .complex128 => op.eval

/-- NumPy's `maximum` (`isMax`) or `minimum` on entries of data type `dt`: `Scalar.maximum` and
`Scalar.minimum` on real numbers, `Complex.maximum` and `Complex.minimum` on complex numbers. -/
@[expose] def extremum (isMax : Bool) : (dt : DType) → dt.type → dt.type → dt.type
  | .bool => if isMax then Scalar.maximum else Scalar.minimum
  | .int8 => if isMax then Scalar.maximum else Scalar.minimum
  | .int16 => if isMax then Scalar.maximum else Scalar.minimum
  | .int32 => if isMax then Scalar.maximum else Scalar.minimum
  | .int64 => if isMax then Scalar.maximum else Scalar.minimum
  | .uint8 => if isMax then Scalar.maximum else Scalar.minimum
  | .uint16 => if isMax then Scalar.maximum else Scalar.minimum
  | .uint32 => if isMax then Scalar.maximum else Scalar.minimum
  | .uint64 => if isMax then Scalar.maximum else Scalar.minimum
  | .float32 => if isMax then Scalar.maximum else Scalar.minimum
  | .float64 => if isMax then Scalar.maximum else Scalar.minimum
  | .complex64 => if isMax then Complex.maximum else Complex.minimum
  | .complex128 => if isMax then Complex.maximum else Complex.minimum

/-- NumPy's `power` on entries of data type `dt`: `NumOps.pow` on integers and floats,
`Complex.pow` on complex numbers; `none` on booleans. -/
@[expose] def pow? : (dt : DType) → Option (dt.type → dt.type → dt.type)
  | .complex64 => some Complex.pow
  | .complex128 => some Complex.pow
  | dt => dt.numOps?.map fun inst => @NumOps.pow _ inst

/-- A binary elementwise function on arrays of any data types, as NumPy's ufuncs dispatch it: for the
data types of the two inputs, the data type of the result and the function that computes an entry
of the result from entries of the inputs (casts included), or the error that NumPy raises. -/
abbrev BinaryLoop := (a b : DType) → Except String ((c : DType) × (a.type → b.type → c.type))

/-- The loop that casts both inputs to `dt` and combines them with `f` into a result of data type
`out`. -/
@[expose] def BinaryLoop.viaCast (dt out : DType) (f : dt.type → dt.type → out.type) : BinaryLoop :=
  fun a b =>
    match cast? a dt, cast? b dt with
    | some ca, some cb => .ok ⟨out, fun x y => f (ca x) (cb y)⟩
    | _, _ => .error s!"cannot cast {a} and {b} to {dt}"

/-- The data type in which NumPy computes the functions that have no loop on booleans
(`floor_divide`, `remainder`, `power`, the shifts): the promoted type, or `int8` for two booleans. -/
@[expose] def noBoolResultType (a b : DType) : DType :=
  if a == .bool && b == .bool then .int8 else resultType a b

/-- The data type in which NumPy computes the functions defined on floating-point numbers only
(`arctan2`, `hypot`, `copysign`, `nextafter`, `logaddexp`): the promoted type if it is a
floating-point type; for booleans and integers, the smallest of `float16`, `float32` and `float64` to
which both cast safely. Fails for complex types, as NumPy, and where NumPy computes in `float16`
(booleans and 8-bit integers), which Numeric does not have. -/
@[expose] def floatResultType (name : String) (a b : DType) : Except String DType :=
  match (resultType a b).kind with
  | .float => .ok (resultType a b)
  | .complex => .error s!"ufunc '{name}' not supported for the input types {a} and {b}"
  | _ =>
    if a.bits ≤ 8 && b.bits ≤ 8 then
      .error s!"ufunc '{name}' computes {a} and {b} in float16, which Numeric does not support"
    else if canCast a .float32 && canCast b .float32 then .ok .float32
    else .ok .float64

/-- The error of a function with no loop for the promoted data type. -/
@[expose] def noLoop (name : String) (a b : DType) : Except String ((c : DType) × (a.type → b.type → c.type)) :=
  .error s!"ufunc '{name}' not supported for the input types {a} and {b}"

/-- NumPy's `floor_divide`: in the promoted type (`int8` for booleans), with `NumOps.floorDivide`;
fails for complex types. -/
@[expose] def floorDivideLoop : BinaryLoop := fun a b =>
  match (noBoolResultType a b).numOps? with
  | some inst => BinaryLoop.viaCast (noBoolResultType a b) _ (@NumOps.floorDivide _ inst) a b
  | none => noLoop "floor_divide" a b

/-- NumPy's `remainder`: in the promoted type (`int8` for booleans), with `NumOps.remainder`; fails
for complex types. -/
@[expose] def remainderLoop : BinaryLoop := fun a b =>
  match (noBoolResultType a b).numOps? with
  | some inst => BinaryLoop.viaCast (noBoolResultType a b) _ (@NumOps.remainder _ inst) a b
  | none => noLoop "remainder" a b

/-- NumPy's `power`: in the promoted type (`int8` for booleans), with `NumOps.pow` or
`Complex.pow`. -/
@[expose] def powLoop : BinaryLoop := fun a b =>
  match (noBoolResultType a b).pow? with
  | some f => BinaryLoop.viaCast (noBoolResultType a b) _ f a b
  | none => noLoop "power" a b

/-- NumPy's `maximum` (`isMax`) or `minimum`: in the promoted type, with `DType.extremum`. -/
@[expose] def extremumLoop (isMax : Bool) : BinaryLoop := fun a b =>
  BinaryLoop.viaCast _ _ ((resultType a b).extremum isMax) a b

/-- A function on floating-point numbers, in the type `floatResultType`. -/
@[expose] def floatLoop (name : String)
    (f : {α : Type} → [FloatOps α] → α → α → α) : BinaryLoop := fun a b =>
  match floatResultType name a b with
  | .ok dt =>
    match dt.floatOps? with
    | some inst => BinaryLoop.viaCast dt dt (@f _ inst) a b
    | none => noLoop name a b
  | .error e => .error e

/-- NumPy's comparisons: exactly on the values when both inputs are booleans or integers (NumPy
compares `int64` and `uint64` exactly), and otherwise in the promoted type, with
`DType.compare`. The result is boolean. -/
@[expose] def compareLoop (op : Comparison) : BinaryLoop := fun a b =>
  match a.toInt?, b.toInt? with
  | some fa, some fb => .ok ⟨.bool, fun x y => op.eval (fa x) (fb y)⟩
  | _, _ => BinaryLoop.viaCast (resultType a b) .bool ((resultType a b).compare op) a b

/-- A bitwise function, in the promoted type, which must be `bool` or an integer type: NumPy rejects
floating-point types, and `uint64` with a signed integer type, which promote to `float64`. -/
@[expose] def bitLoop (name : String) (f : {α : Type} → [BitOps α] → α → α → α) : BinaryLoop :=
  fun a b =>
    match (resultType a b).bitOps? with
    | some inst => BinaryLoop.viaCast (resultType a b) _ (@f _ inst) a b
    | none => noLoop name a b

/-- A shift, in the promoted integer type (`int8` for booleans). -/
@[expose] def shiftLoop (name : String) (f : {α : Type} → [ShiftOps α] → α → α → α) :
    BinaryLoop := fun a b =>
  match (noBoolResultType a b).shiftOps? with
  | some inst => BinaryLoop.viaCast (noBoolResultType a b) _ (@f _ inst) a b
  | none => noLoop name a b

/-- A logical function: both inputs are cast to `bool` (nonzero entries are true), on every data
type. -/
@[expose] def logicalLoop (f : Bool → Bool → Bool) : BinaryLoop := fun a b =>
  BinaryLoop.viaCast .bool .bool f a b

end DType

namespace AnyNDArray

/-- Combines `a` and `b` entry by entry with the function that `loop` chooses for their data types,
after broadcasting them to their common shape; fails if `loop` fails (NumPy's type resolution) or if
the shapes do not broadcast together. -/
def apply2? (loop : DType.BinaryLoop) (a b : AnyNDArray) : Except String AnyNDArray :=
  match loop a.dtype b.dtype with
  | .error e => .error e
  | .ok ⟨out, f⟩ =>
    match NDArray.zipWith? f a.arr b.arr with
    | some c => .ok ⟨out, c⟩
    | none => .error s!"shapes {a.shape} and {b.shape} do not broadcast together"

/-- NumPy's `floor_divide` with promotion and broadcasting (`DType.floorDivideLoop`). -/
def floorDivide? (a b : AnyNDArray) : Except String AnyNDArray := apply2? DType.floorDivideLoop a b

/-- NumPy's `remainder` with promotion and broadcasting (`DType.remainderLoop`). -/
def remainder? (a b : AnyNDArray) : Except String AnyNDArray := apply2? DType.remainderLoop a b

/-- Whether NumPy rejects `power` with these arguments because of a negative integer exponent: the
result has a signed integer data type and entries, and an entry of `b` is negative. -/
def negativeIntPower (b c : AnyNDArray) : Bool :=
  match b.dtype.toInt? with
  | some f => c.dtype.kind == .int && 0 < c.shape.size && b.arr.toList.any (f · < 0)
  | none => false

/-- NumPy's `power` with promotion and broadcasting (`DType.powLoop`). Fails, as NumPy, if the
result has a signed integer type and an exponent is negative. -/
def pow? (a b : AnyNDArray) : Except String AnyNDArray :=
  match apply2? DType.powLoop a b with
  | .ok c =>
    if negativeIntPower b c then .error "Integers to negative integer powers are not allowed."
    else .ok c
  | .error e => .error e

/-- NumPy's `maximum` with promotion and broadcasting (`DType.extremumLoop`). -/
def maximum? (a b : AnyNDArray) : Except String AnyNDArray := apply2? (DType.extremumLoop true) a b

/-- NumPy's `minimum` with promotion and broadcasting (`DType.extremumLoop`). -/
def minimum? (a b : AnyNDArray) : Except String AnyNDArray := apply2? (DType.extremumLoop false) a b

/-- NumPy's `arctan2` with promotion and broadcasting (`DType.floatLoop`). -/
def atan2? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "arctan2" FloatOps.atan2) a b

/-- NumPy's `hypot` with promotion and broadcasting (`DType.floatLoop`). -/
def hypot? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "hypot" FloatOps.hypot) a b

/-- NumPy's `copysign` with promotion and broadcasting (`DType.floatLoop`). -/
def copysign? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "copysign" FloatOps.copysign) a b

/-- NumPy's `nextafter` with promotion and broadcasting (`DType.floatLoop`). -/
def nextafter? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "nextafter" FloatOps.nextafter) a b

/-- NumPy's `logaddexp` with promotion and broadcasting (`DType.floatLoop`). -/
def logaddexp? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.floatLoop "logaddexp" FloatOps.logaddexp) a b

/-- NumPy's comparison `op` with promotion and broadcasting (`DType.compareLoop`): a boolean
array. -/
def compare? (op : DType.Comparison) (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.compareLoop op) a b

/-- NumPy's `equal` with promotion and broadcasting. -/
def equal? (a b : AnyNDArray) : Except String AnyNDArray := compare? .equal a b

/-- NumPy's `not_equal` with promotion and broadcasting. -/
def notEqual? (a b : AnyNDArray) : Except String AnyNDArray := compare? .notEqual a b

/-- NumPy's `less` with promotion and broadcasting. -/
def less? (a b : AnyNDArray) : Except String AnyNDArray := compare? .less a b

/-- NumPy's `less_equal` with promotion and broadcasting. -/
def lessEqual? (a b : AnyNDArray) : Except String AnyNDArray := compare? .lessEqual a b

/-- NumPy's `greater` with promotion and broadcasting. -/
def greater? (a b : AnyNDArray) : Except String AnyNDArray := compare? .greater a b

/-- NumPy's `greater_equal` with promotion and broadcasting. -/
def greaterEqual? (a b : AnyNDArray) : Except String AnyNDArray := compare? .greaterEqual a b

/-- NumPy's `bitwise_and` with promotion and broadcasting (`DType.bitLoop`). -/
def bitwiseAnd? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.bitLoop "bitwise_and" BitOps.bitwiseAnd) a b

/-- NumPy's `bitwise_or` with promotion and broadcasting (`DType.bitLoop`). -/
def bitwiseOr? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.bitLoop "bitwise_or" BitOps.bitwiseOr) a b

/-- NumPy's `bitwise_xor` with promotion and broadcasting (`DType.bitLoop`). -/
def bitwiseXor? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.bitLoop "bitwise_xor" BitOps.bitwiseXor) a b

/-- NumPy's `left_shift` with promotion and broadcasting (`DType.shiftLoop`). -/
def bitwiseLeftShift? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.shiftLoop "left_shift" ShiftOps.leftShift) a b

/-- NumPy's `right_shift` with promotion and broadcasting (`DType.shiftLoop`). -/
def bitwiseRightShift? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.shiftLoop "right_shift" ShiftOps.rightShift) a b

/-- NumPy's `logical_and` on arrays of any data types (`DType.logicalLoop`). -/
def logicalAnd? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.logicalLoop (· && ·)) a b

/-- NumPy's `logical_or` on arrays of any data types (`DType.logicalLoop`). -/
def logicalOr? (a b : AnyNDArray) : Except String AnyNDArray :=
  apply2? (DType.logicalLoop (· || ·)) a b

/-- NumPy's `logical_xor` on arrays of any data types (`DType.logicalLoop`). -/
def logicalXor? (a b : AnyNDArray) : Except String AnyNDArray := apply2? (DType.logicalLoop xor) a b

/-- `floorDivide?`, panicking on failure. -/
def floorDivide! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.floorDivide? b)
/-- `remainder?`, panicking on failure. -/
def remainder! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.remainder? b)
/-- `pow?`, panicking on failure. -/
def pow! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.pow? b)
/-- `maximum?`, panicking on failure. -/
def maximum! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.maximum? b)
/-- `minimum?`, panicking on failure. -/
def minimum! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.minimum? b)
/-- `atan2?`, panicking on failure. -/
def atan2! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.atan2? b)
/-- `hypot?`, panicking on failure. -/
def hypot! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.hypot? b)
/-- `copysign?`, panicking on failure. -/
def copysign! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.copysign? b)
/-- `nextafter?`, panicking on failure. -/
def nextafter! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.nextafter? b)
/-- `logaddexp?`, panicking on failure. -/
def logaddexp! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logaddexp? b)
/-- `equal?`, panicking on failure. -/
def equal! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.equal? b)
/-- `notEqual?`, panicking on failure. -/
def notEqual! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.notEqual? b)
/-- `less?`, panicking on failure. -/
def less! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.less? b)
/-- `lessEqual?`, panicking on failure. -/
def lessEqual! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.lessEqual? b)
/-- `greater?`, panicking on failure. -/
def greater! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.greater? b)
/-- `greaterEqual?`, panicking on failure. -/
def greaterEqual! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.greaterEqual? b)
/-- `bitwiseAnd?`, panicking on failure. -/
def bitwiseAnd! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseAnd? b)
/-- `bitwiseOr?`, panicking on failure. -/
def bitwiseOr! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseOr? b)
/-- `bitwiseXor?`, panicking on failure. -/
def bitwiseXor! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseXor? b)
/-- `bitwiseLeftShift?`, panicking on failure. -/
def bitwiseLeftShift! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseLeftShift? b)
/-- `bitwiseRightShift?`, panicking on failure. -/
def bitwiseRightShift! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.bitwiseRightShift? b)
/-- `logicalAnd?`, panicking on failure. -/
def logicalAnd! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logicalAnd? b)
/-- `logicalOr?`, panicking on failure. -/
def logicalOr! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logicalOr? b)
/-- `logicalXor?`, panicking on failure. -/
def logicalXor! (a b : AnyNDArray) : AnyNDArray := getOrPanic (a.logicalXor? b)

end AnyNDArray

end Numeric
