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

/-- `max` or `min`: arguments `axes` and `keepdims`. On booleans, `fb` computes it, stopping as
soon as the result is known. -/
macro "cli_maxMin " name:term:max f:term:max fb:term : term =>
  `((
  op1 $name fun a args => match args with
    | [axes, keepdims] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      let res : {α : Type} → [Storage α] → [HasDType α] → Option (NDArray α) → Result := fun
        | some r => ok r
        | none => .error "invalid axes, or zero-size array to a reduction without identity"
      if a.dtype == .bool then
        res (($fb : NDArray Bool → Option (List Int) → Bool → Option (NDArray Bool)) (← cast Bool a)
          axes (keepdims == "true"))
      else
        withAny a fun x =>
          res (($f : {α : Type} → [CliAny α] → NDArray α → Option (List Int) → Bool → Option (NDArray α)) x
            axes (keepdims == "true"))
    | _ => .error "expected the arguments axes and keepdims" : Op))

/-- `argmax` or `argmin`: arguments `axis` and `keepdims`. The positions are written as `int64`.
On booleans, `fb` computes it, stopping as soon as the result is known. -/
macro "cli_argMaxMin " name:term:max f:term:max fb:term : term =>
  `((
  op1 $name fun a args => match args with
    | [axis, keepdims] => do
      let some axis := parseAxis? axis | .error s!"bad axis {axis}"
      let res : Option (NDArray Nat) → Result := fun
        | some r => ok (r.map Int64.ofNat)
        | none => .error "invalid axis, or empty sequence"
      if a.dtype == .bool then
        res (($fb : NDArray Bool → Option Int → Bool → Option (NDArray Nat)) (← cast Bool a) axis
          (keepdims == "true"))
      else
        withAny a fun x =>
          res (($f : {α : Type} → [CliAny α] → NDArray α → Option Int → Bool → Option (NDArray Nat)) x
            axis (keepdims == "true"))
    | _ => .error "expected the arguments axis and keepdims" : Op))

/-- Runs `k` on a real floating-point input, or on an `int64` input converted to `float64`, as
`mean` does. -/
macro "withMeanInput " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .int64 => do ($k : NDArray Float → Result) ((← cast Int64 $a).map Int64.toFloat)
  | _ => withFloat $a $k : Result))

/-- `var` or `std`: arguments `axes`, `correction` and `keepdims`. -/
macro "cli_moment " name:term:max f:term : term =>
  `((
  op1 $name fun a args => match args with
    | [axes, correction, keepdims] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      withMeanInput a fun x => do
        let some c := parseDecimal? correction | .error s!"bad correction {correction}"
        match axisMask x.ndim axes with
        | none => .error s!"invalid axes {axes}"
        | some _ => ok (($f : {α : Type} → [CliFloat α] → NDArray α → Option (List Int) → α → Bool → NDArray α) x axes c (keepdims == "true"))
    | _ => .error "expected the arguments axes, correction and keepdims" : Op))

/-- `cumulative_sum` or `cumulative_prod`: arguments `axis` and `include_initial`. -/
macro "cli_cumulative " name:term:max f:term:max init:term : term =>
  `((
  op1 $name fun a args => match args with
    | [axis, incl] => do
      let some axis := parseAxis? axis | .error s!"bad axis {axis}"
      withReal a fun x => match x.cumulative? $f $init axis (incl == "true") with
        | some r => ok r
        | none => .error s!"invalid axis {axis} for an array of shape {x.shape}"
    | _ => .error "expected the arguments axis and include_initial" : Op))

/-- The statistical operations. -/
def ops : List Op := [
  -- On booleans, `max` stops at the first `true` entry of a fiber and `min` at the first `false`
  -- one, as NumPy does: `max?` and `min?` with the early exit of `reduceFoldFirstUntil?`.
  cli_maxMin "max" (fun x axes keepdims => x.max? axes keepdims)
    fun x axes keepdims => x.reduceFoldFirstUntil? Scalar.maximum (fun acc y => decide (y < acc)) id
      (fun acc y h => by simp only [Scalar.maximum, h, Bool.true_or, ↓reduceIte]) (by decide)
      default axes keepdims,
  cli_maxMin "min" (fun x axes keepdims => x.min? axes keepdims)
    fun x axes keepdims => x.reduceFoldFirstUntil? Scalar.minimum (fun acc y => decide (acc < y)) (! ·)
      (fun acc y h => by simp only [Scalar.minimum, h, Bool.true_or, ↓reduceIte]) (by decide)
      default axes keepdims,
  -- On booleans, `argmax` stops at the first `true` entry and `argmin` at the first `false` one:
  -- `argmax?` and `argmin?` with the early exit of `reduceArgBestUntil?`.
  cli_argMaxMin "argmax" (fun x axis keepdims => x.argmax? axis keepdims)
    fun x axis keepdims => x.reduceArgBestUntil? Scalar.argmaxBetter id (by decide) axis keepdims,
  cli_argMaxMin "argmin" (fun x axis keepdims => x.argmin? axis keepdims)
    fun x axis keepdims => x.reduceArgBestUntil? Scalar.argminBetter (! ·) (by decide) axis keepdims,
  op1 "mean" fun a args => match args with
    | [axes, keepdims] => do
      let some axes := parseAxes axes | .error s!"bad axes {axes}"
      withMeanInput a fun x => match axisMask x.ndim axes with
        | none => .error s!"invalid axes {axes}"
        | some _ => ok (x.mean axes (keepdims == "true"))
    | _ => .error "expected the arguments axes and keepdims",
  cli_moment "var" fun x axes c keepdims => x.var axes c keepdims,
  cli_moment "std" fun x axes c keepdims => x.std axes c keepdims,
  cli_cumulative "cumulative_sum" (· + ·) 0,
  cli_cumulative "cumulative_prod" (· * ·) 1
]

end NumericCli.Statistics
