import NumericCli.Statistics
import NumericCli.Search

/-!
# `numeric-cli`: keyword arguments

The operations with NumPy's keyword arguments that the other areas do not take:

* `sum_dtype OUT IN AXES KEEPDIMS DTYPE` and `prod_dtype …`, NumPy's `sum` and `prod` with
  `dtype` (`none` for NumPy's default, which accumulates narrow integers in `int64` or `uint64`);
* `cumulative_sum_dtype OUT IN AXIS INCLUDE_INITIAL DTYPE` and `cumulative_prod_dtype …`;
* `tensordot_axes OUT A B AXES_A AXES_B`, NumPy's `tensordot(a, b, axes=(AXES_A, AXES_B))` with
  comma-separated lists of axes (empty for no axis), on arrays of the same real data type;
* `searchsorted_sorter OUT X1 X2 SORTER SIDE`, NumPy's `searchsorted` with `sorter`, on arrays `X1`
  and `X2` of the same data type and an integer array `SORTER`.
-/

open Numeric NumericCli.Elementwise

namespace NumericCli.Keywords

/-- Parses a data type argument: `none`, or the name of a data type. -/
def parseDType (s : String) : Option (Option DType) :=
  if s == "none" then some none else (DType.ofName? s).map some

/-- A reduction with a `dtype`: arguments `axes`, `keepdims` and `dtype`. -/
def reduceOp (name : String)
    (f : AnyNDArray → Option (List Int) → Bool → Option DType → Result) : Op :=
  Statistics.op1 name fun a args => match args with
    | [axes, keepdims, dtype] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      let some keepdims := parseBool keepdims | .error s!"bad flag {keepdims}"
      let some dtype := parseDType dtype | .error s!"bad data type {dtype}"
      f a axes keepdims dtype
    | _ => .error "expected the arguments axes, keepdims and dtype"

/-- A cumulative operation with a `dtype`: arguments `axis`, `include_initial` and `dtype`. -/
def cumulativeOp (name : String)
    (f : AnyNDArray → Option Int → Bool → Option DType → Result) : Op :=
  Statistics.op1 name fun a args => match args with
    | [axis, incl, dtype] => do
      let some axis := Statistics.parseAxis? axis | .error s!"bad axis {axis}"
      let some incl := parseBool incl | .error s!"bad flag {incl}"
      let some dtype := parseDType dtype | .error s!"bad data type {dtype}"
      f a axis incl dtype
    | _ => .error "expected the arguments axis, include_initial and dtype"

/-- The indices of a sorter, as natural numbers. A negative index, which NumPy rejects when it
reads it, becomes `n`, which is out of range too. NumPy takes the integer types that cast safely to
`int64`; it rejects `uint64`, booleans and floats. -/
def sorterIndices (a : AnyNDArray) (n : Nat) : Except String (NDArray Nat) :=
  let ofInt (i : Int) : Nat := if i < 0 then n else i.toNat
  match a.dtype with
  | .int8 => do return (← cast Int8 a).map fun v => ofInt v.toInt
  | .int16 => do return (← cast Int16 a).map fun v => ofInt v.toInt
  | .int32 => do return (← cast Int32 a).map fun v => ofInt v.toInt
  | .int64 => do return (← cast Int64 a).map fun v => ofInt v.toInt
  | .uint8 => do return (← cast UInt8 a).map fun v => v.toNat
  | .uint16 => do return (← cast UInt16 a).map fun v => v.toNat
  | .uint32 => do return (← cast UInt32 a).map fun v => v.toNat
  | dt => .error s!"sorter of data type {dt}: sorter must only contain integers"

/-- The operations with keyword arguments. -/
def ops : List Op := [
  reduceOp "sum_dtype" fun a axes keepdims dtype => a.sum? axes keepdims dtype,
  reduceOp "prod_dtype" fun a axes keepdims dtype => a.prod? axes keepdims dtype,
  cumulativeOp "cumulative_sum_dtype" fun a axis incl dtype => a.cumulativeSum? axis incl dtype,
  cumulativeOp "cumulative_prod_dtype" fun a axis incl dtype => a.cumulativeProd? axis incl dtype,
  ⟨"tensordot_axes", 2, fun out ins args => match ins, args with
    | [a, b], [axesA, axesB] => finish out do
      let some axesA := parseInts axesA | .error s!"bad axes {axesA}"
      let some axesB := parseInts axesB | .error s!"bad axes {axesB}"
      withReal a fun x => do
        let y ← castLike x b
        match x.tensordotAxes? y axesA axesB with
        | some c => ok c
        | none => .error s!"axes {axesA} and {axesB} do not fit the shapes {x.shape} and {y.shape}"
    | _, _ => reject "expected two inputs and two lists of axes"⟩,
  ⟨"searchsorted_sorter", 3, fun out ins args => match ins, args with
    | [a, b, s], [side] => withOrd2 a b fun x1 x2 => do
      let right ← if side == "left" then pure false else if side == "right" then pure true
        else return ← reject s!"bad side {side}"
      match sorterIndices s x1.shape.size with
      | .error e => reject e
      | .ok sorter =>
        match NDArray.searchsortedSorter? x1 x2 sorter right with
        | some c => write out (toInt64 c)
        | none => reject "x1 and sorter must be 1-dimensional with the same length, and the indices of sorter in range"
    | _, _ => reject "expected three inputs and a side"⟩
]

end NumericCli.Keywords
