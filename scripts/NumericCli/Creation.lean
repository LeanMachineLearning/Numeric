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

/-- Runs `k` at the element type of a real numeric data type; rejects `bool` and the complex
types. -/
def withCreate (dt : DType) (k : {α : Type} → [CliCreate α] → IO UInt32) : IO UInt32 :=
  match dt with
  | .int8 => k (α := Int8)
  | .int16 => k (α := Int16)
  | .int32 => k (α := Int32)
  | .int64 => k (α := Int64)
  | .uint8 => k (α := UInt8)
  | .uint16 => k (α := UInt16)
  | .uint32 => k (α := UInt32)
  | .uint64 => k (α := UInt64)
  | .float32 => k (α := Float32)
  | .float64 => k (α := Float)
  | dt => reject s!"data type {dt} is not supported by this operation in numeric-cli"

/-- The zero and the one of `Bool`, as NumPy's `False` and `True`. -/
instance : Zero Bool := ⟨false⟩
instance : One Bool := ⟨true⟩

/-- Runs `k` on an array of any real data type, with its zero and one. -/
def withZeroOne (a : AnyNDArray)
    (k : {α : Type} → [Storage α] → [HasDType α] → [Zero α] → [One α] → NDArray α → IO UInt32) :
    IO UInt32 :=
  match a.dtype with
  | .bool => (tryAs Bool a k).getD (reject "unreachable")
  | dt => withCreate dt fun {α} _ => (tryAs α a k).getD (reject "unreachable")

/-- Runs `k` on an array of any real data type, with NumPy's difference: `!=` on booleans and the
subtraction on numbers. -/
def withDiff (a : AnyNDArray)
    (k : {α : Type} → [Storage α] → [HasDType α] → (α → α → α) → NDArray α → IO UInt32) :
    IO UInt32 :=
  match a.dtype with
  | .bool => (tryAs Bool a (k (· != ·))).getD (reject "unreachable")
  | dt => withCreate dt fun {α} _ => (tryAs α a (k (· - ·))).getD (reject "unreachable")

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
        withCreate dt fun {α} _ =>
          match (NDArray.arange? a b c : Option (NDArray α)) with
          | some r => write out r
          | none => reject "arange: invalid arguments"
      | _, _, _ =>
        let some dt := parseDType dtype .float64 | reject s!"bad data type {dtype}"
        withCreate dt fun {α} _ =>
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
  Join.listOp "meshgrid" 1 fun out xs args => match args with
    | ["xy"] => writeList out (NDArray.meshgrid xs .xy)
    | ["ij"] => writeList out (NDArray.meshgrid xs .ij)
    | _ => reject "bad indexing",
  Join.listOp "broadcast_arrays" 0 fun out xs _ =>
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
      withCreate dt fun {α} _ => write out (NDArray.empty (dims.map Int.toNat) : NDArray α)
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
    | [a, v], [] => withZeroOne a fun {α} _ _ _ _ x =>
      match HasDType.ofAny? (α := α) v with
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
      withDiff a fun {α} _ _ f x => do
        let some pre := pre.mapM (HasDType.ofAny? (α := α)) | reject "prepend: other data type"
        let some app := app.mapM (HasDType.ofAny? (α := α)) | reject "append: other data type"
        match x.diffWith? f n.toNat axis pre app with
        | some r => write out r
        | none => reject "diff: invalid axis or arrays"
    | _ => reject "bad arguments"⟩
]

end NumericCli.Creation
