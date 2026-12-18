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
class CliReal (α : Type) extends CliAny α, NumOps α, Add α, Sub α, Mul α, Neg α, Zero α, One α,
    Conjugate α

/-- The element types of `numeric-cli`'s functions on floating-point numbers. -/
class CliFloat (α : Type) extends CliReal α, FloatOps α, Div α, OfScientific α, PairwiseSumOps α

/-- The element types of `numeric-cli`'s bitwise functions: integers and booleans. -/
class CliBits (α : Type) extends Storage α, HasDType α, BitOps α

/-- The element types of `numeric-cli`'s shifts: integers. -/
class CliShift (α : Type) extends Storage α, HasDType α, ShiftOps α

instance : CliAny Bool := { decLt := inferInstance, decLe := inferInstance }
instance : CliAny Complex64 := { decLt := inferInstance, decLe := inferInstance }
instance : CliAny Complex128 := { decLt := inferInstance, decLe := inferInstance }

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
@[specialize] def ok {α : Type} [Storage α] [HasDType α] (a : NDArray α) : Result := .ok (HasDType.toAny a)

/-- The input `a` as an array of entries of type `α`, if it has this data type. -/
@[specialize] def cast (α : Type) [Storage α] [HasDType α] (a : AnyNDArray) : Except String (NDArray α) :=
  match HasDType.ofAny? (α := α) a with
  | some x => .ok x
  | none => .error s!"data type {a.dtype} where {HasDType.dtype α} was expected"

/-- The input `b` as an array of the data type of `x`. Mixed data types are not supported. -/
@[specialize] def castLike {α : Type} [Storage α] [HasDType α] (_ : NDArray α) (b : AnyNDArray) :
    Except String (NDArray α) :=
  cast α b

/-- Rejects a data type. -/
def unsupported (a : AnyNDArray) : Result :=
  .error s!"data type {a.dtype} is not supported by this operation"

/-- Runs `k` on the input, of any data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withAny " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .bool => cast Bool $a >>= $k
  | .int8 => cast Int8 $a >>= $k
  | .int16 => cast Int16 $a >>= $k
  | .int32 => cast Int32 $a >>= $k
  | .int64 => cast Int64 $a >>= $k
  | .uint8 => cast UInt8 $a >>= $k
  | .uint16 => cast UInt16 $a >>= $k
  | .uint32 => cast UInt32 $a >>= $k
  | .uint64 => cast UInt64 $a >>= $k
  | .float32 => cast Float32 $a >>= $k
  | .float64 => cast Float $a >>= $k
  | .complex64 => cast Complex64 $a >>= $k
  | .complex128 => cast Complex128 $a >>= $k : Result))

/-- Runs `k` on the input, of an integer or real floating-point data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withReal " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .int8 => cast Int8 $a >>= $k
  | .int16 => cast Int16 $a >>= $k
  | .int32 => cast Int32 $a >>= $k
  | .int64 => cast Int64 $a >>= $k
  | .uint8 => cast UInt8 $a >>= $k
  | .uint16 => cast UInt16 $a >>= $k
  | .uint32 => cast UInt32 $a >>= $k
  | .uint64 => cast UInt64 $a >>= $k
  | .float32 => cast Float32 $a >>= $k
  | .float64 => cast Float $a >>= $k
  | _ => unsupported $a : Result))

/-- Runs `k` on the input, of a real floating-point data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withFloat " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .float32 => cast Float32 $a >>= $k
  | .float64 => cast Float $a >>= $k
  | _ => unsupported $a : Result))

/-- Runs `k` on the input, of a boolean or integer data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withBits " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .bool => cast Bool $a >>= $k
  | .int8 => cast Int8 $a >>= $k
  | .int16 => cast Int16 $a >>= $k
  | .int32 => cast Int32 $a >>= $k
  | .int64 => cast Int64 $a >>= $k
  | .uint8 => cast UInt8 $a >>= $k
  | .uint16 => cast UInt16 $a >>= $k
  | .uint32 => cast UInt32 $a >>= $k
  | .uint64 => cast UInt64 $a >>= $k
  | _ => unsupported $a : Result))

/-- Runs `k` on the input, of an integer data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withShift " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .int8 => cast Int8 $a >>= $k
  | .int16 => cast Int16 $a >>= $k
  | .int32 => cast Int32 $a >>= $k
  | .int64 => cast Int64 $a >>= $k
  | .uint8 => cast UInt8 $a >>= $k
  | .uint16 => cast UInt16 $a >>= $k
  | .uint32 => cast UInt32 $a >>= $k
  | .uint64 => cast UInt64 $a >>= $k
  | _ => unsupported $a : Result))

/-- Runs `k` on the input, of a complex data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withComplex " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .complex64 => cast Complex64 $a >>= $k
  | .complex128 => cast Complex128 $a >>= $k
  | _ => unsupported $a : Result))

/-- Runs `kf` on a real floating-point input and `kc` on a complex one. -/
macro "withInexact " a:term:max kf:term:max kc:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .complex64 | .complex128 => withComplex $a $kc
  | _ => withFloat $a $kf : Result))

/-- Runs `kr` on an integer or real input and `kc` on a complex one. -/
macro "withNumeric " a:term:max kr:term:max kc:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .complex64 | .complex128 => withComplex $a $kc
  | _ => withReal $a $kr : Result))

/-- Whether the data type is an integer type. -/
def isIntegerType : DType → Bool
  | .bool | .float32 | .float64 => false
  | _ => true

/-! ### Operations -/

/-- Writes the result of an operation, or rejects it. -/
def finish (out : Out) : Result → IO UInt32
  | .ok a => do out.saveAny a; return 0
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
@[specialize] def zip {α β : Type} [Storage α] [Storage β] [HasDType β] (f : α → α → β) (x y : NDArray α) :
    Result :=
  match NDArray.zipWith? f x y with
  | some c => ok c
  | none => .error s!"shapes {x.shape} and {y.shape} do not broadcast together"

/-- A binary function on integers and floats. -/
macro "cli_real2 " name:term:max f:term : term =>
  `((
  op2 $name fun a b => withReal a fun x => do zip $f x (← castLike x b) : Op))

/-- A binary function on floats. -/
macro "cli_float2 " name:term:max f:term : term =>
  `((
  op2 $name fun a b => withFloat a fun x => do zip $f x (← castLike x b) : Op))

/-- A comparison, on all data types. -/
macro "cli_compare2 " name:term:max f:term : term =>
  `((
  op2 $name fun a b => withAny a fun x => do zip $f x (← castLike x b) : Op))

/-- A bitwise function, on integers and booleans. -/
macro "cli_bits2 " name:term:max f:term : term =>
  `((
  op2 $name fun a b => withBits a fun x => do zip $f x (← castLike x b) : Op))

/-- A shift, on integers. -/
macro "cli_shift2 " name:term:max f:term : term =>
  `((
  op2 $name fun a b => withShift a fun x => do zip $f x (← castLike x b) : Op))

/-- A logical function, on booleans. -/
def bool2 (name : String) (f : Bool → Bool → Bool) : Op :=
  op2 name fun a b => do zip f (← cast Bool a) (← cast Bool b)

-- Each operation is compiled once per data type (`withAny` and the like copy it into each branch).
set_option maxHeartbeats 2000000 in
/-- The elementwise operations. -/
def ops : List Op := [
  -- Unary functions on integers and floats.
  op1 "abs" (withReal · fun x => ok x.abs),
  op1 "positive" (withReal · fun x => ok x.positive),
  op1 "square" (withNumeric · (fun x => ok x.square) fun x => ok x.square),
  op1 "sign" (withNumeric · (fun x => ok x.sign) fun x => ok x.csign),
  op1 "floor" (withReal · fun x => ok x.floor),
  op1 "ceil" (withReal · fun x => ok x.ceil),
  op1 "trunc" (withReal · fun x => ok x.trunc),
  op1 "round" (withNumeric · (fun x => ok x.round) fun x => ok x.cround),
  op1 "isnan" (withNumeric · (fun x => ok x.isnan) fun x => ok x.cisnan),
  op1 "isinf" (withNumeric · (fun x => ok x.isinf) fun x => ok x.cisinf),
  op1 "isfinite" (withNumeric · (fun x => ok x.isfinite) fun x => ok x.cisfinite),
  -- Unary functions on floats.
  op1 "reciprocal" (withInexact · (fun x => ok x.reciprocal) fun x => ok x.creciprocal),
  op1 "signbit" (withFloat · fun x => ok x.signbit),
  op1 "sqrt" (withInexact · (fun x => ok x.sqrt) fun x => ok x.csqrt),
  op1 "exp" (withInexact · (fun x => ok x.exp) fun x => ok x.cexp),
  op1 "expm1" (withInexact · (fun x => ok x.expm1) fun x => ok x.cexpm1),
  op1 "log" (withInexact · (fun x => ok x.log) fun x => ok x.clog),
  op1 "log1p" (withInexact · (fun x => ok x.log1p) fun x => ok x.clog1p),
  op1 "log2" (withInexact · (fun x => ok x.log2) fun x => ok x.clog2),
  op1 "log10" (withInexact · (fun x => ok x.log10) fun x => ok x.clog10),
  op1 "sin" (withInexact · (fun x => ok x.sin) fun x => ok x.csin),
  op1 "cos" (withInexact · (fun x => ok x.cos) fun x => ok x.ccos),
  op1 "tan" (withInexact · (fun x => ok x.tan) fun x => ok x.ctan),
  op1 "arcsin" (withInexact · (fun x => ok x.asin) fun x => ok x.casin),
  op1 "arccos" (withInexact · (fun x => ok x.acos) fun x => ok x.cacos),
  op1 "arctan" (withInexact · (fun x => ok x.atan) fun x => ok x.catan),
  op1 "sinh" (withInexact · (fun x => ok x.sinh) fun x => ok x.csinh),
  op1 "cosh" (withInexact · (fun x => ok x.cosh) fun x => ok x.ccosh),
  op1 "tanh" (withInexact · (fun x => ok x.tanh) fun x => ok x.ctanh),
  op1 "arcsinh" (withInexact · (fun x => ok x.asinh) fun x => ok x.casinh),
  op1 "arccosh" (withInexact · (fun x => ok x.acosh) fun x => ok x.cacosh),
  op1 "arctanh" (withInexact · (fun x => ok x.atanh) fun x => ok x.catanh),
  -- Bitwise and logical not.
  op1 "invert" (withBits · fun x => ok x.bitwiseInvert),
  op1 "logical_not" fun a => do ok (← cast Bool a).logicalNot,
  -- Binary functions on integers and floats.
  cli_real2 "floor_divide" NumOps.floorDivide,
  cli_real2 "remainder" NumOps.remainder,
  op2 "maximum" fun a b => withNumeric a (fun x => do zip Scalar.maximum x (← castLike x b))
    fun x => do zip Complex.maximum x (← castLike x b),
  op2 "minimum" fun a b => withNumeric a (fun x => do zip Scalar.minimum x (← castLike x b))
    fun x => do zip Complex.minimum x (← castLike x b),
  -- NumPy rejects negative integer exponents, unless the result is empty.
  op2 "power" fun a b => withNumeric a (fun x => do
    let y ← castLike x b
    let r ← zip NumOps.pow x y
    if isIntegerType a.dtype && 0 < r.shape.size && y.toList.any (· < 0) then
      .error "integers to negative integer powers are not allowed"
    else .ok r) fun x => do zip Complex.pow x (← castLike x b),
  -- Binary functions on floats.
  cli_float2 "divide" (· / ·),
  cli_float2 "arctan2" FloatOps.atan2,
  cli_float2 "hypot" FloatOps.hypot,
  cli_float2 "copysign" FloatOps.copysign,
  cli_float2 "nextafter" FloatOps.nextafter,
  cli_float2 "logaddexp" FloatOps.logaddexp,
  -- Comparisons.
  cli_compare2 "equal" (· == ·),
  cli_compare2 "not_equal" (· != ·),
  cli_compare2 "less" fun x y => decide (x < y),
  cli_compare2 "less_equal" fun x y => decide (x ≤ y),
  cli_compare2 "greater" fun x y => decide (x > y),
  cli_compare2 "greater_equal" fun x y => decide (x ≥ y),
  -- Bitwise and logical functions.
  cli_bits2 "bitwise_and" BitOps.bitwiseAnd,
  cli_bits2 "bitwise_or" BitOps.bitwiseOr,
  cli_bits2 "bitwise_xor" BitOps.bitwiseXor,
  cli_shift2 "left_shift" ShiftOps.leftShift,
  cli_shift2 "right_shift" ShiftOps.rightShift,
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
    -- `NDArray.clip`, which writes in place in a copy of `x` when the bounds have one entry each.
    match broadcastShapes3 x.shape lo.shape hi.shape with
    | some _ => ok (x.clip lo hi)
    | none => .error s!"shapes {x.shape}, {lo.shape} and {hi.shape} do not broadcast together"
]

end NumericCli.Elementwise
