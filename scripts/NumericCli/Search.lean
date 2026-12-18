import NumericCli.Sort

/-!
# `numeric-cli`: searching

`searchsorted` (`numeric-cli searchsorted OUT X1 X2 SIDE`, with `SIDE` either `left` or `right`),
`nonzero` (one result per axis, see `NumericCli.Join`) and `count_nonzero`
(`numeric-cli count_nonzero OUT IN AXES KEEPDIMS`).
-/

open Numeric

namespace NumericCli.Search

/-- The operations of `Numeric.NDArray.Search`. -/
def ops : List Op := [
  ⟨"searchsorted", 2, fun out ins args => match ins, args with
    | [a, b], [side] => withOrd2 a b fun x1 x2 => do
      let right ← if side == "left" then pure false else if side == "right" then pure true
        else return ← reject s!"bad side {side}"
      match NDArray.searchsorted? x1 x2 right with
      | some c => write out (toInt64 c)
      | none => reject "x1 must be 1-dimensional"
    | _, _ => reject "expected two inputs and a side"⟩,
  cli_ordUnary "nonzero" fun out x args => match args with
    | [] => match x.nonzero? with
      | some cs => writeList out (cs.map toInt64)
      | none => reject "nonzero of a 0-dimensional array"
    | _ => reject "bad arguments",
  cli_ordUnary "count_nonzero" fun out x args => match args with
    | [axes, keepdims] => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      match x.countNonzero? axes keepdims with
      | some c => write out (toInt64 c)
      | none => reject "invalid axes"
    | _ => reject "bad arguments"
]

end NumericCli.Search
