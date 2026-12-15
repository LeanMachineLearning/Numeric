import NumericCli.Common

/-!
# `numeric-cli`: elementwise functions

The elementwise functions of `Numeric.NDArray.Elementwise`, on every data type where NumPy defines
them. Binary and ternary functions take arrays of the same data type (NumPy would promote mixed
types), and broadcast them.

The operations are named as NumPy's functions: `arctan2`, `power`, `left_shift`, `invert`, …
-/

open Numeric

namespace NumericCli.Elementwise

/-! ### Data types -/

/-- The element types of the operations of `numeric-cli` on all data types: comparisons, `where`,
`max`, `argmax`, … -/
class CliAny (α : Type) extends Storage α, HasDType α, LT α, LE α, BEq α, Inhabited α where
  decLt : DecidableLT α
  decLe : DecidableLE α

attribute [instance_reducible, instance] CliAny.decLt CliAny.decLe

/-- The element types of `numeric-cli`'s functions on real numbers: integers and floats. -/
class CliReal (α : Type) extends CliAny α, NumOps α, Add α, Sub α, Mul α, Neg α, Zero α, One α

/-- The element types of `numeric-cli`'s functions on floating-point numbers. -/
class CliFloat (α : Type) extends CliReal α, FloatOps α, Div α, OfScientific α

/-- The element types of `numeric-cli`'s bitwise functions: integers and booleans. -/
class CliBits (α : Type) extends Storage α, HasDType α, BitOps α

/-- The element types of `numeric-cli`'s shifts: integers. -/
class CliShift (α : Type) extends Storage α, HasDType α, ShiftOps α

instance : CliAny Bool := { decLt := inferInstance, decLe := inferInstance }

instance : CliReal Int8 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal Int16 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal Int32 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal Int64 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal UInt8 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal UInt16 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal UInt32 := { decLt := inferInstance, decLe := inferInstance }
instance : CliReal UInt64 := { decLt := inferInstance, decLe := inferInstance }
instance : CliFloat Float32 := { decLt := inferInstance, decLe := inferInstance }
instance : CliFloat Float := { decLt := inferInstance, decLe := inferInstance }

instance : CliBits Bool := {}
instance : CliBits Int8 := {}
instance : CliBits Int16 := {}
instance : CliBits Int32 := {}
instance : CliBits Int64 := {}
instance : CliBits UInt8 := {}
instance : CliBits UInt16 := {}
instance : CliBits UInt32 := {}
instance : CliBits UInt64 := {}

instance : CliShift Int8 := {}
instance : CliShift Int16 := {}
instance : CliShift Int32 := {}
instance : CliShift Int64 := {}
instance : CliShift UInt8 := {}
instance : CliShift UInt16 := {}
instance : CliShift UInt32 := {}
instance : CliShift UInt64 := {}

/-! ### Dispatch on the data type -/

/-- The result of an operation: an array, or the reason why NumPy rejects the operation. -/
abbrev Result := Except String AnyNDArray

/-- An array as a result. -/
def ok {α : Type} [Storage α] [HasDType α] (a : NDArray α) : Result := .ok (HasDType.toAny a)

/-- The input `a` as an array of entries of type `α`, if it has this data type. -/
def cast (α : Type) [Storage α] [HasDType α] (a : AnyNDArray) : Except String (NDArray α) :=
  match HasDType.ofAny? (α := α) a with
  | some x => .ok x
  | none => .error s!"data type {a.dtype} where {HasDType.dtype α} was expected"

/-- The input `b` as an array of the data type of `x`. Mixed data types are not supported. -/
def castLike {α : Type} [Storage α] [HasDType α] (_ : NDArray α) (b : AnyNDArray) :
    Except String (NDArray α) :=
  cast α b

/-- Rejects a data type. -/
def unsupported (a : AnyNDArray) : Result :=
  .error s!"data type {a.dtype} is not supported by this operation"

/-- Runs `k` on any input. -/
def withAny (a : AnyNDArray) (k : {α : Type} → [CliAny α] → NDArray α → Result) : Result :=
  match a.dtype with
  | .bool => cast Bool a >>= k
  | .int8 => cast Int8 a >>= k
  | .int16 => cast Int16 a >>= k
  | .int32 => cast Int32 a >>= k
  | .int64 => cast Int64 a >>= k
  | .uint8 => cast UInt8 a >>= k
  | .uint16 => cast UInt16 a >>= k
  | .uint32 => cast UInt32 a >>= k
  | .uint64 => cast UInt64 a >>= k
  | .float32 => cast Float32 a >>= k
  | .float64 => cast Float a >>= k
  | .complex64 | .complex128 => unsupported a

/-- Runs `k` on an integer or floating-point input. -/
def withReal (a : AnyNDArray) (k : {α : Type} → [CliReal α] → NDArray α → Result) : Result :=
  match a.dtype with
  | .int8 => cast Int8 a >>= k
  | .int16 => cast Int16 a >>= k
  | .int32 => cast Int32 a >>= k
  | .int64 => cast Int64 a >>= k
  | .uint8 => cast UInt8 a >>= k
  | .uint16 => cast UInt16 a >>= k
  | .uint32 => cast UInt32 a >>= k
  | .uint64 => cast UInt64 a >>= k
  | .float32 => cast Float32 a >>= k
  | .float64 => cast Float a >>= k
  | .bool | .complex64 | .complex128 => unsupported a

/-- Runs `k` on a floating-point input. -/
def withFloat (a : AnyNDArray) (k : {α : Type} → [CliFloat α] → NDArray α → Result) : Result :=
  match a.dtype with
  | .float32 => cast Float32 a >>= k
  | .float64 => cast Float a >>= k
  | _ => unsupported a

/-- Runs `k` on an integer or boolean input. -/
def withBits (a : AnyNDArray) (k : {α : Type} → [CliBits α] → NDArray α → Result) : Result :=
  match a.dtype with
  | .bool => cast Bool a >>= k
  | .int8 => cast Int8 a >>= k
  | .int16 => cast Int16 a >>= k
  | .int32 => cast Int32 a >>= k
  | .int64 => cast Int64 a >>= k
  | .uint8 => cast UInt8 a >>= k
  | .uint16 => cast UInt16 a >>= k
  | .uint32 => cast UInt32 a >>= k
  | .uint64 => cast UInt64 a >>= k
  | _ => unsupported a

/-- Runs `k` on an integer input. -/
def withShift (a : AnyNDArray) (k : {α : Type} → [CliShift α] → NDArray α → Result) : Result :=
  match a.dtype with
  | .int8 => cast Int8 a >>= k
  | .int16 => cast Int16 a >>= k
  | .int32 => cast Int32 a >>= k
  | .int64 => cast Int64 a >>= k
  | .uint8 => cast UInt8 a >>= k
  | .uint16 => cast UInt16 a >>= k
  | .uint32 => cast UInt32 a >>= k
  | .uint64 => cast UInt64 a >>= k
  | _ => unsupported a

/-- Whether the data type is an integer type. -/
def isIntegerType : DType → Bool
  | .bool | .float32 | .float64 => false
  | _ => true

/-! ### Operations -/

/-- Writes the result of an operation, or rejects it. -/
def finish (out : String) : Result → IO UInt32
  | .ok a => do a.save out; return 0
  | .error e => reject e

/-- An operation with one input and no argument. -/
def op1 (name : String) (run : AnyNDArray → Result) : Op :=
  ⟨name, 1, fun out ins args => match ins, args with
    | [a], [] => finish out (run a)
    | _, _ => reject "expected one input and no argument"⟩

/-- An operation with two inputs and no argument. -/
def op2 (name : String) (run : AnyNDArray → AnyNDArray → Result) : Op :=
  ⟨name, 2, fun out ins args => match ins, args with
    | [a, b], [] => finish out (run a b)
    | _, _ => reject "expected two inputs and no argument"⟩

/-- An operation with three inputs and no argument. -/
def op3 (name : String) (run : AnyNDArray → AnyNDArray → AnyNDArray → Result) : Op :=
  ⟨name, 3, fun out ins args => match ins, args with
    | [a, b, c], [] => finish out (run a b c)
    | _, _ => reject "expected three inputs and no argument"⟩

/-- Combines two arrays of the same data type with `f`, with broadcasting. -/
def zip {α β : Type} [Storage α] [Storage β] [HasDType β] (f : α → α → β) (x y : NDArray α) :
    Result :=
  match NDArray.zipWith? f x y with
  | some c => ok c
  | none => .error s!"shapes {x.shape} and {y.shape} do not broadcast together"

/-- A binary function on integers and floats. -/
def real2 (name : String) (f : {α : Type} → [CliReal α] → α → α → α) : Op :=
  op2 name fun a b => withReal a fun x => do zip f x (← castLike x b)

/-- A binary function on floats. -/
def float2 (name : String) (f : {α : Type} → [CliFloat α] → α → α → α) : Op :=
  op2 name fun a b => withFloat a fun x => do zip f x (← castLike x b)

/-- A comparison, on all data types. -/
def compare2 (name : String) (f : {α : Type} → [CliAny α] → α → α → Bool) : Op :=
  op2 name fun a b => withAny a fun x => do zip f x (← castLike x b)

/-- A bitwise function, on integers and booleans. -/
def bits2 (name : String) (f : {α : Type} → [CliBits α] → α → α → α) : Op :=
  op2 name fun a b => withBits a fun x => do zip f x (← castLike x b)

/-- A shift, on integers. -/
def shift2 (name : String) (f : {α : Type} → [CliShift α] → α → α → α) : Op :=
  op2 name fun a b => withShift a fun x => do zip f x (← castLike x b)

/-- A logical function, on booleans. -/
def bool2 (name : String) (f : Bool → Bool → Bool) : Op :=
  op2 name fun a b => do zip f (← cast Bool a) (← cast Bool b)

/-- The elementwise operations. -/
def ops : List Op := [
  -- Unary functions on integers and floats.
  op1 "abs" (withReal · fun x => ok x.abs),
  op1 "positive" (withReal · fun x => ok x.positive),
  op1 "square" (withReal · fun x => ok x.square),
  op1 "sign" (withReal · fun x => ok x.sign),
  op1 "floor" (withReal · fun x => ok x.floor),
  op1 "ceil" (withReal · fun x => ok x.ceil),
  op1 "trunc" (withReal · fun x => ok x.trunc),
  op1 "round" (withReal · fun x => ok x.round),
  op1 "isnan" (withReal · fun x => ok x.isnan),
  op1 "isinf" (withReal · fun x => ok x.isinf),
  op1 "isfinite" (withReal · fun x => ok x.isfinite),
  -- Unary functions on floats.
  op1 "reciprocal" (withFloat · fun x => ok x.reciprocal),
  op1 "signbit" (withFloat · fun x => ok x.signbit),
  op1 "sqrt" (withFloat · fun x => ok x.sqrt),
  op1 "exp" (withFloat · fun x => ok x.exp),
  op1 "expm1" (withFloat · fun x => ok x.expm1),
  op1 "log" (withFloat · fun x => ok x.log),
  op1 "log1p" (withFloat · fun x => ok x.log1p),
  op1 "log2" (withFloat · fun x => ok x.log2),
  op1 "log10" (withFloat · fun x => ok x.log10),
  op1 "sin" (withFloat · fun x => ok x.sin),
  op1 "cos" (withFloat · fun x => ok x.cos),
  op1 "tan" (withFloat · fun x => ok x.tan),
  op1 "arcsin" (withFloat · fun x => ok x.asin),
  op1 "arccos" (withFloat · fun x => ok x.acos),
  op1 "arctan" (withFloat · fun x => ok x.atan),
  op1 "sinh" (withFloat · fun x => ok x.sinh),
  op1 "cosh" (withFloat · fun x => ok x.cosh),
  op1 "tanh" (withFloat · fun x => ok x.tanh),
  op1 "arcsinh" (withFloat · fun x => ok x.asinh),
  op1 "arccosh" (withFloat · fun x => ok x.acosh),
  op1 "arctanh" (withFloat · fun x => ok x.atanh),
  -- Bitwise and logical not.
  op1 "invert" (withBits · fun x => ok x.bitwiseInvert),
  op1 "logical_not" fun a => do ok (← cast Bool a).logicalNot,
  -- Binary functions on integers and floats.
  real2 "floor_divide" NumOps.floorDivide,
  real2 "remainder" NumOps.remainder,
  real2 "maximum" Scalar.maximum,
  real2 "minimum" Scalar.minimum,
  -- NumPy rejects negative integer exponents, unless the result is empty.
  op2 "power" fun a b => withReal a fun x => do
    let y ← castLike x b
    let r ← zip NumOps.pow x y
    if isIntegerType a.dtype && 0 < r.shape.size && y.toList.any (· < 0) then
      .error "integers to negative integer powers are not allowed"
    else .ok r,
  -- Binary functions on floats.
  float2 "divide" (· / ·),
  float2 "arctan2" FloatOps.atan2,
  float2 "hypot" FloatOps.hypot,
  float2 "copysign" FloatOps.copysign,
  float2 "nextafter" FloatOps.nextafter,
  float2 "logaddexp" FloatOps.logaddexp,
  -- Comparisons.
  compare2 "equal" (· == ·),
  compare2 "not_equal" (· != ·),
  compare2 "less" fun x y => decide (x < y),
  compare2 "less_equal" fun x y => decide (x ≤ y),
  compare2 "greater" fun x y => decide (x > y),
  compare2 "greater_equal" fun x y => decide (x ≥ y),
  -- Bitwise and logical functions.
  bits2 "bitwise_and" BitOps.bitwiseAnd,
  bits2 "bitwise_or" BitOps.bitwiseOr,
  bits2 "bitwise_xor" BitOps.bitwiseXor,
  shift2 "left_shift" ShiftOps.leftShift,
  shift2 "right_shift" ShiftOps.rightShift,
  bool2 "logical_and" (· && ·),
  bool2 "logical_or" (· || ·),
  bool2 "logical_xor" xor,
  -- Ternary functions.
  op3 "where" fun c a b => withAny a fun x => do
    let c ← cast Bool c
    let y ← castLike x b
    match NDArray.zipWith3? (fun c x y => if c then x else y) c x y with
    | some r => ok r
    | none => .error s!"shapes {c.shape}, {x.shape} and {y.shape} do not broadcast together",
  op3 "clip" fun a lo hi => withReal a fun x => do
    let lo ← castLike x lo
    let hi ← castLike x hi
    match NDArray.zipWith3? Scalar.clip x lo hi with
    | some r => ok r
    | none => .error s!"shapes {x.shape}, {lo.shape} and {hi.shape} do not broadcast together"
]

end NumericCli.Elementwise
