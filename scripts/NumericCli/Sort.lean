import NumericCli.Join

/-!
# `numeric-cli`: sorting

`sort` and `argsort`: `numeric-cli sort OUT IN AXIS DESCENDING STABLE`, with `AXIS` an integer or
`none`, and `DESCENDING`, `STABLE` either `true` or `false`. Numeric's sorts are always stable.
-/

open Numeric

namespace NumericCli

/-- The element types of the operations that compare entries. -/
class CliOrd (α : Type) extends Storage α, HasDType α, SortOrder α, BEq α, Truthy α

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

/-- Runs `k` on an array whose entries can be compared. -/
def withOrd (a : AnyNDArray) (k : {α : Type} → [CliOrd α] → NDArray α → IO UInt32) : IO UInt32 :=
  (tryAs Bool a k <|> tryAs Int8 a k <|> tryAs Int16 a k <|> tryAs Int32 a k <|> tryAs Int64 a k <|>
    tryAs UInt8 a k <|> tryAs UInt16 a k <|> tryAs UInt32 a k <|> tryAs UInt64 a k <|>
    tryAs Float32 a k <|> tryAs Float a k).getD
    (reject s!"data type {a.dtype} is not supported by this operation in numeric-cli")

/-- Runs `k` on two arrays of the same data type whose entries can be compared. -/
def withOrd2 (a b : AnyNDArray) (k : {α : Type} → [CliOrd α] → NDArray α → NDArray α → IO UInt32) :
    IO UInt32 :=
  withOrd a fun {α} _ x => match HasDType.ofAny? (α := α) b with
    | some y => k x y
    | none => reject "numeric-cli needs arrays of the same data type"

/-- A unary operation on an array whose entries can be compared. -/
def ordUnary (name : String)
    (f : {α : Type} → [CliOrd α] → String → NDArray α → List String → IO UInt32) : Op :=
  ⟨name, 1, fun out ins args => match ins with
    | [a] => withOrd a fun x => f out x args
    | _ => reject "expected one input"⟩

/-- Parses `true` or `false`. -/
def parseBool (s : String) : Option Bool :=
  if s == "true" then some true else if s == "false" then some false else none

namespace Sorting

/-- The operations of `Numeric.NDArray.Sort`. -/
def ops : List Op := [
  ordUnary "sort" fun out x args => match args with
    | [axis, descending, stable] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      let some descending := parseBool descending | reject s!"bad flag {descending}"
      let some stable := parseBool stable | reject s!"bad flag {stable}"
      match x.sort? axis descending stable with
      | some c => write out c
      | none => reject "axis out of range"
    | _ => reject "bad arguments",
  ordUnary "argsort" fun out x args => match args with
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
