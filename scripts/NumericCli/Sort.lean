import NumericCli.Join

/-!
# `numeric-cli`: sorting

`sort` and `argsort`: `numeric-cli sort OUT IN AXIS DESCENDING STABLE`, with `AXIS` an integer or
`none`, and `DESCENDING`, `STABLE` either `true` or `false`. Numeric's sorts are always stable.
-/

open Numeric

namespace NumericCli

/-- The element types of the operations that compare entries. -/
class CliOrd (α : Type) extends Storage α, HasDType α, SortOrder α, BEq α, Truthy α,
  LawfulSortBEq α

instance : CliOrd Bool := {}
instance : CliOrd Int8 := {}
instance : CliOrd Int16 := {}
instance : CliOrd Int32 := {}
instance : CliOrd Int64 := {}
instance : CliOrd UInt8 := {}
instance : CliOrd UInt16 := {}
instance : CliOrd UInt32 := {}
instance : CliOrd UInt64 := {}
instance : CliOrd Float32 := {}
instance : CliOrd Float := {}

/-- Runs `k` on the input, of an ordered data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withOrd " a:term:max k:term : term => `((
  (tryAs Bool $a $k <|>
    tryAs Int8 $a $k <|>
    tryAs Int16 $a $k <|>
    tryAs Int32 $a $k <|>
    tryAs Int64 $a $k <|>
    tryAs UInt8 $a $k <|>
    tryAs UInt16 $a $k <|>
    tryAs UInt32 $a $k <|>
    tryAs UInt64 $a $k <|>
    tryAs Float32 $a $k <|>
    tryAs Float $a $k).getD
    (reject s!"data type {($a : AnyNDArray).dtype} is not supported by this operation in numeric-cli") : IO UInt32))

/-- Runs `k` on two inputs of the same ordered data type. -/
macro "withOrd2 " a:term:max b:term:max k:term : term => `((
  withOrd $a fun x => match sameTypeAs? x $b with
    | some y => ($k : {α : Type} → [CliOrd α] → NDArray α → NDArray α → IO UInt32) x y
    | none => reject "numeric-cli needs arrays of the same data type" : IO UInt32))

/-- A unary operation on an array whose entries can be compared. -/
macro "cli_ordUnary " name:term:max f:term : term =>
  `((
  ⟨$name, 1, fun out ins args => match ins with
    | [a] => withOrd a fun x => ($f : {α : Type} → [CliOrd α] → Out → NDArray α → List String → IO UInt32) out x args
    | _ => reject "expected one input"⟩ : Op))

/-- Parses `true` or `false`. -/
def parseBool (s : String) : Option Bool :=
  if s == "true" then some true else if s == "false" then some false else none

namespace Sorting

/-- The operations of `Numeric.NDArray.Sort`. -/
def ops : List Op := [
  cli_ordUnary "sort" fun out x args => match args with
    | [axis, descending, stable] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      let some descending := parseBool descending | reject s!"bad flag {descending}"
      let some stable := parseBool stable | reject s!"bad flag {stable}"
      match x.sort? axis descending stable with
      | some c => write out c
      | none => reject "axis out of range"
    | _ => reject "bad arguments",
  cli_ordUnary "argsort" fun out x args => match args with
    | [axis, descending, stable] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      let some descending := parseBool descending | reject s!"bad flag {descending}"
      let some stable := parseBool stable | reject s!"bad flag {stable}"
      match x.argsort? axis descending stable with
      | some c => write out (toInt64 c)
      | none => reject "axis out of range"
    | _ => reject "bad arguments"
]

end Sorting

end NumericCli
