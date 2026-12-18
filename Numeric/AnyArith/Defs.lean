/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.Properties.Cast
public import Numeric.Scalar.Complex

/-!
# Data types of the arithmetic on arrays of any data types

The functions on data types that `Numeric.AnyArith` and its code (`Numeric.AnyArith.Impl`) share:
the data types in which NumPy computes its binary functions (`divResultType`, `noBoolResultType`,
`floatResultType`), the operations on the entries of each data type (`DType.add`, `DType.numOps?`,
…), and NumPy's choice of a loop for two data types (`BinaryLoop`, `floorDivideLoop`, …).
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

end Numeric
