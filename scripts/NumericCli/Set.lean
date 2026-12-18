import NumericCli.Search

/-!
# `numeric-cli`: set functions

`unique_values` (one result), `unique_counts` (values and counts), `unique_inverse` (values and
inverse indices), `unique_all` (values, indices, inverse indices and counts), written as several
results (see `NumericCli.Join`), and `isin` (`numeric-cli isin OUT X1 X2 INVERT`).
-/

open Numeric

namespace NumericCli.SetOps

/-- The operations of `Numeric.NDArray.Set`. -/
def ops : List Op := [
  cli_ordUnary "unique_values" fun out x args => match args with
    | [] => write out x.uniqueValues
    | _ => reject "bad arguments",
  cli_ordUnary "unique_counts" fun out x args => match args with
    | [] => do
      let (v, c) := x.uniqueCounts
      writeAt out 0 v
      writeAt out 1 (toInt64 c)
      return 0
    | _ => reject "bad arguments",
  cli_ordUnary "unique_inverse" fun out x args => match args with
    | [] => do
      let (v, i) := x.uniqueInverse
      writeAt out 0 v
      writeAt out 1 (toInt64 i)
      return 0
    | _ => reject "bad arguments",
  cli_ordUnary "unique_all" fun out x args => match args with
    | [] => do
      let u := x.uniqueAll
      writeAt out 0 u.values
      writeAt out 1 (toInt64 u.indices)
      writeAt out 2 (toInt64 u.inverseIndices)
      writeAt out 3 (toInt64 u.counts)
      return 0
    | _ => reject "bad arguments",
  ⟨"isin", 2, fun out ins args => match ins, args with
    | [a, b], [invert] => withOrd2 a b fun x1 x2 => do
      let some invert := parseBool invert | reject s!"bad flag {invert}"
      write out (NDArray.isin x1 x2 invert)
    | _, _ => reject "expected two inputs and a flag"⟩
]

end NumericCli.SetOps
