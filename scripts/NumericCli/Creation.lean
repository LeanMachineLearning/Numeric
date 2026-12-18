import NumericCli.Join

/-!
# `numeric-cli`: creation and utility functions

The operations of `Numeric.NDArray.Creation` (`arange`, `linspace`, `meshgrid`, `tril`, `triu`,
`empty`, `empty_like`, `full_like`, `zeros_like`, `ones_like`) and of `Numeric.NDArray.Utility`
(`diff`, `broadcast_arrays`).

Scalar arguments of `arange` and `linspace` are written `i:N` for the integer `N` and `f:B` for the
`float64` whose bits are the unsigned integer `B`, so that they pass exactly.
-/

open Numeric

namespace NumericCli.Creation

/-- The element types of the numeric creation functions. -/
class CliCreate (α : Type) extends Storage α, HasDType α, CastTarget α, Add α, Sub α, Mul α,
  Zero α, One α

instance : CliCreate Int8 := {}
instance : CliCreate Int16 := {}
instance : CliCreate Int32 := {}
instance : CliCreate Int64 := {}
instance : CliCreate UInt8 := {}
instance : CliCreate UInt16 := {}
instance : CliCreate UInt32 := {}
instance : CliCreate UInt64 := {}
instance : CliCreate Float32 := {}
instance : CliCreate Float := {}

/-- Runs `k` at the element type of the data type `dt`, an integer or real floating-point one. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withCreate " dt:term:max k:term : term => `((
  match ($dt : DType) with
  | .int8 => ($k : (α : Type) → CliCreate α → IO UInt32) Int8 inferInstance
  | .int16 => ($k : (α : Type) → CliCreate α → IO UInt32) Int16 inferInstance
  | .int32 => ($k : (α : Type) → CliCreate α → IO UInt32) Int32 inferInstance
  | .int64 => ($k : (α : Type) → CliCreate α → IO UInt32) Int64 inferInstance
  | .uint8 => ($k : (α : Type) → CliCreate α → IO UInt32) UInt8 inferInstance
  | .uint16 => ($k : (α : Type) → CliCreate α → IO UInt32) UInt16 inferInstance
  | .uint32 => ($k : (α : Type) → CliCreate α → IO UInt32) UInt32 inferInstance
  | .uint64 => ($k : (α : Type) → CliCreate α → IO UInt32) UInt64 inferInstance
  | .float32 => ($k : (α : Type) → CliCreate α → IO UInt32) Float32 inferInstance
  | .float64 => ($k : (α : Type) → CliCreate α → IO UInt32) Float inferInstance
  | dt => reject s!"data type {dt} is not supported by this operation in numeric-cli" : IO UInt32))

/-- The zero and the one of `Bool`, as NumPy's `False` and `True`. -/
instance : Zero Bool := ⟨false⟩
instance : One Bool := ⟨true⟩

/-- Runs `k` on the input, of a boolean, integer or real floating-point data type. -/
macro "withZeroOne " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .bool => (tryAs Bool $a $k).getD (reject "unreachable")
  | dt => withCreate dt fun α _ => (tryAs α $a $k).getD (reject "unreachable") : IO UInt32))

/-- Runs `k` on the input, with the difference of its data type (`!=` on booleans). -/
macro "withDiff " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .bool => (tryAs Bool $a (($k : {α : Type} → [Storage α] → [HasDType α] → (α → α → α) → NDArray α →
      IO UInt32) (· != ·))).getD (reject "unreachable")
  | dt => withCreate dt fun α _ => (tryAs α $a (($k : {α : Type} → [Storage α] → [HasDType α] →
      (α → α → α) → NDArray α → IO UInt32) (· - ·))).getD (reject "unreachable") : IO UInt32))

/-- A scalar argument: an integer or a `float64`. -/
inductive Scalar where
  | int (x : Int)
  | float (x : Float)

/-- Parses `i:N` (the integer `N`) or `f:B` (the `float64` with bits `B`). -/
def parseScalar (s : String) : Option Scalar :=
  if s.startsWith "i:" then (s.drop 2).toString.toInt?.map .int
  else if s.startsWith "f:" then (s.drop 2).toString.toNat?.map fun b => .float (Float.ofBits b.toUInt64)
  else none

/-- A scalar argument as a float, as Python converts an integer in an operation with a float. -/
def Scalar.toFloat : Scalar → Float
  | .int x => Float.ofInt x
  | .float x => x

/-- Parses a data type: `none` gives the default `d`. -/
def parseDType (s : String) (d : DType) : Option DType :=
  if s == "none" then some d else DType.ofName? s

/-- The operations of `Numeric.NDArray.Creation` and `Numeric.NDArray.Utility`. -/
def ops : List Op := [
  ⟨"arange", 0, fun out _ args => match args with
    | [start, stop, step, dtype] => do
      let some start := parseScalar start | reject s!"bad start {start}"
      let some stop := parseScalar stop | reject s!"bad stop {stop}"
      let some step := parseScalar step | reject s!"bad step {step}"
      match start, stop, step with
      | .int a, .int b, .int c =>
        let some dt := parseDType dtype .int64 | reject s!"bad data type {dtype}"
        withCreate dt fun α _ =>
          match (NDArray.arange? a b c : Option (NDArray α)) with
          | some r => write out r
          | none => reject "arange: invalid arguments"
      | _, _, _ =>
        let some dt := parseDType dtype .float64 | reject s!"bad data type {dtype}"
        withCreate dt fun α _ =>
          match (NDArray.arangeFloat? start.toFloat stop.toFloat step.toFloat :
              Option (NDArray α)) with
          | some r => write out r
          | none => reject "arange: invalid arguments"
    | _ => reject "bad arguments"⟩,
  ⟨"logspace", 0, fun out _ args => match args with
    | [start, stop, num, endpoint, base] => do
      let some start := parseScalar start | reject s!"bad start {start}"
      let some stop := parseScalar stop | reject s!"bad stop {stop}"
      let some base := parseScalar base | reject s!"bad base {base}"
      let some num := num.toNat? | reject s!"bad number {num}"
      write out (NDArray.logspace start.toFloat stop.toFloat num (endpoint == "true") base.toFloat)
    | _ => reject "expected start, stop, num, endpoint and base"⟩,
  ⟨"geomspace", 0, fun out _ args => match args with
    | [start, stop, num, endpoint] => do
      let some start := parseScalar start | reject s!"bad start {start}"
      let some stop := parseScalar stop | reject s!"bad stop {stop}"
      let some num := num.toNat? | reject s!"bad number {num}"
      match NDArray.geomspace? start.toFloat stop.toFloat num (endpoint == "true") with
      | some r => write out r
      | none => reject "geometric sequence cannot include zero"
    | _ => reject "expected start, stop, num and endpoint"⟩,
  ⟨"identity", 0, fun out _ args => match args with
    | [n] => do
      let some n := n.toNat? | reject s!"bad size {n}"
      write out (NDArray.identity (α := Float) n)
    | _ => reject "expected the size"⟩,
  ⟨"linspace", 0, fun out _ args => match args with
    | [start, stop, num, endpoint, dtype] => do
      let some start := parseScalar start | reject s!"bad start {start}"
      let some stop := parseScalar stop | reject s!"bad stop {stop}"
      let some num := num.toInt? | reject s!"bad number {num}"
      if num < 0 then reject "negative number of samples" else
      let endpoint := endpoint == "true"
      match dtype with
      | "float64" => write out (NDArray.linspace start.toFloat stop.toFloat num.toNat endpoint)
      | "float32" =>
        write out (NDArray.linspace start.toFloat.toFloat32 stop.toFloat.toFloat32 num.toNat endpoint)
      | _ => reject s!"bad data type {dtype}"
    | _ => reject "bad arguments"⟩,
  cli_listOp "meshgrid" 1 fun out xs args => match args with
    | ["xy"] => writeList out (NDArray.meshgrid xs .xy)
    | ["ij"] => writeList out (NDArray.meshgrid xs .ij)
    | _ => reject "bad indexing",
  cli_listOp "broadcast_arrays" 0 fun out xs _ =>
    match NDArray.broadcastArrays? xs with
    | some rs => writeList out rs
    | none => reject "shapes do not broadcast together",
  ⟨"tril", 1, fun out ins args => match ins, args with
    | [a], [k] => withZeroOne a fun x => do
      let some k := k.toInt? | reject s!"bad diagonal {k}"
      match x.tril? k with
      | some r => write out r
      | none => reject "tril of a 0-dimensional array"
    | _, _ => reject "bad arguments"⟩,
  ⟨"triu", 1, fun out ins args => match ins, args with
    | [a], [k] => withZeroOne a fun x => do
      let some k := k.toInt? | reject s!"bad diagonal {k}"
      match x.triu? k with
      | some r => write out r
      | none => reject "triu of a 0-dimensional array"
    | _, _ => reject "bad arguments"⟩,
  ⟨"empty", 0, fun out _ args => match args with
    | [dims, dtype] => do
      let some dims := parseInts dims | reject s!"bad shape {dims}"
      if dims.any (· < 0) then reject "negative dimensions" else
      let some dt := DType.ofName? dtype | reject s!"bad data type {dtype}"
      if dt == .bool then write out (NDArray.empty (dims.map Int.toNat) : NDArray Bool) else
      withCreate dt fun α _ => write out (NDArray.empty (dims.map Int.toNat) : NDArray α)
    | _ => reject "bad arguments"⟩,
  ⟨"empty_like", 1, fun out ins args => match ins, args with
    | [a], [] => withZeroOne a fun x => write out x.emptyLike
    | _, _ => reject "bad arguments"⟩,
  ⟨"zeros_like", 1, fun out ins args => match ins, args with
    | [a], [] => withZeroOne a fun x => write out x.zerosLike
    | _, _ => reject "bad arguments"⟩,
  ⟨"ones_like", 1, fun out ins args => match ins, args with
    | [a], [] => withZeroOne a fun x => write out x.onesLike
    | _, _ => reject "bad arguments"⟩,
  ⟨"full_like", 2, fun out ins args => match ins, args with
    | [a, v], [] => withZeroOne a fun x =>
      match sameTypeAs? x v with
      | some v =>
        if h : v.shape = [] then write out (x.fullLike (v.item h))
        else reject "the fill value must be a scalar"
      | none => reject "the fill value must have the data type of the array"
    | _, _ => reject "bad arguments"⟩,
  ⟨"diff", 0, fun out _ args => match args with
    | [a, n, axis, pre, app] => do
      let some n := n.toInt? | reject s!"bad order {n}"
      if n < 0 then reject "negative order" else
      let some axis := axis.toInt? | reject s!"bad axis {axis}"
      let a ← AnyNDArray.load a
      let pre ← if pre == "none" then pure none else some <$> AnyNDArray.load pre
      let app ← if app == "none" then pure none else some <$> AnyNDArray.load app
      withDiff a fun f x => do
        let some pre := pre.mapM (sameTypeAs? x) | reject "prepend: other data type"
        let some app := app.mapM (sameTypeAs? x) | reject "append: other data type"
        match x.diffWith? f n.toNat axis pre app with
        | some r => write out r
        | none => reject "diff: invalid axis or arrays"
    | _ => reject "bad arguments"⟩
]

end NumericCli.Creation
