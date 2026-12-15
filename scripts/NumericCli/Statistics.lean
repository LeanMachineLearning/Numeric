import NumericCli.Elementwise

/-!
# `numeric-cli`: statistical functions

`max`, `min`, `mean`, `var`, `std`, `argmax`, `argmin`, `cumulative_sum` and `cumulative_prod`, with
the arguments of NumPy's functions. `mean`, `var` and `std` convert `int64` arrays to `float64`
first, as NumPy does.
-/

open Numeric NumericCli.Elementwise

namespace NumericCli.Statistics

/-- Parses a decimal number, `-12.5` or `3`, rounding to the nearest float of type `α`. -/
def parseDecimal? {α : Type} [OfScientific α] [Neg α] (s : String) : Option α :=
  let (neg, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  match s.splitOn "." with
  | [i] => i.toNat?.map fun m => sign neg (OfScientific.ofScientific m false 0)
  | [i, f] =>
    if f.isEmpty then none
    else (i ++ f).toNat?.map fun m => sign neg (OfScientific.ofScientific m true f.length)
  | _ => none
where
  sign (neg : Bool) (x : α) : α := if neg then -x else x

/-- Parses a single axis: `none` or an integer. -/
def parseAxis? (s : String) : Option (Option Int) :=
  if s == "none" then some none else s.toInt?.map some

/-- An operation with one input and string arguments. -/
def op1 (name : String) (run : AnyNDArray → List String → Result) : Op :=
  ⟨name, 1, fun out ins args => match ins with
    | [a] => finish out (run a args)
    | _ => reject "expected one input"⟩

/-- `max` or `min`: arguments `axes` and `keepdims`. -/
def maxMin (name : String)
    (f : {α : Type} → [CliAny α] → NDArray α → Option (List Int) → Bool → Option (NDArray α)) :
    Op :=
  op1 name fun a args => match args with
    | [axes, keepdims] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      withAny a fun x => match f x axes (keepdims == "true") with
        | some r => ok r
        | none => .error "invalid axes, or zero-size array to a reduction without identity"
    | _ => .error "expected the arguments axes and keepdims"

/-- `argmax` or `argmin`: arguments `axis` and `keepdims`. The positions are written as `int64`. -/
def argMaxMin (name : String)
    (f : {α : Type} → [CliAny α] → NDArray α → Option Int → Bool → Option (NDArray Nat)) : Op :=
  op1 name fun a args => match args with
    | [axis, keepdims] => do
      let some axis := parseAxis? axis | .error s!"bad axis {axis}"
      withAny a fun x => match f x axis (keepdims == "true") with
        | some r => ok (r.map Int64.ofNat)
        | none => .error "invalid axis, or empty sequence"
    | _ => .error "expected the arguments axis and keepdims"

/-- Runs `k` on a floating-point input, converting `int64` to `float64` as NumPy's `mean` does. -/
def withMeanInput (a : AnyNDArray) (k : {α : Type} → [CliFloat α] → NDArray α → Result) : Result :=
  match a.dtype with
  | .int64 => do k ((← cast Int64 a).map Int64.toFloat)
  | _ => withFloat a k

/-- `var` or `std`: arguments `axes`, `correction` and `keepdims`. -/
def moment (name : String)
    (f : {α : Type} → [CliFloat α] → NDArray α → Option (List Int) → α → Bool → NDArray α) : Op :=
  op1 name fun a args => match args with
    | [axes, correction, keepdims] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      withMeanInput a fun x => do
        let some c := parseDecimal? correction | .error s!"bad correction {correction}"
        match axisMask x.ndim axes with
        | none => .error s!"invalid axes {axes}"
        | some _ => ok (f x axes c (keepdims == "true"))
    | _ => .error "expected the arguments axes, correction and keepdims"

/-- `cumulative_sum` or `cumulative_prod`: arguments `axis` and `include_initial`. -/
def cumulative (name : String) (f : {α : Type} → [CliReal α] → α → α → α)
    (init : {α : Type} → [CliReal α] → α) : Op :=
  op1 name fun a args => match args with
    | [axis, incl] => do
      let some axis := parseAxis? axis | .error s!"bad axis {axis}"
      withReal a fun x => match x.cumulative? f init axis (incl == "true") with
        | some r => ok r
        | none => .error s!"invalid axis {axis} for an array of shape {x.shape}"
    | _ => .error "expected the arguments axis and include_initial"

/-- The statistical operations. -/
def ops : List Op := [
  maxMin "max" fun x axes keepdims => x.max? axes keepdims,
  maxMin "min" fun x axes keepdims => x.min? axes keepdims,
  argMaxMin "argmax" fun x axis keepdims => x.argmax? axis keepdims,
  argMaxMin "argmin" fun x axis keepdims => x.argmin? axis keepdims,
  op1 "mean" fun a args => match args with
    | [axes, keepdims] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      withMeanInput a fun x => match axisMask x.ndim axes with
        | none => .error s!"invalid axes {axes}"
        | some _ => ok (x.mean axes (keepdims == "true"))
    | _ => .error "expected the arguments axes and keepdims",
  moment "var" fun x axes c keepdims => x.var axes c keepdims,
  moment "std" fun x axes c keepdims => x.std axes c keepdims,
  cumulative "cumulative_sum" (· + ·) 0,
  cumulative "cumulative_prod" (· * ·) 1
]

end NumericCli.Statistics
