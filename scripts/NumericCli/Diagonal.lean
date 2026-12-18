/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Creation
import NumericCli.Keywords
import NumericCli.Sort

/-!
# `numeric-cli`: diagonals, traces, outer products and `argwhere`

The operations of `Numeric.NDArray.Diagonal`: `diagonal`, `trace` (with NumPy's `dtype`), `diag`,
`outer` (both inputs of the same data type) and `argwhere`.
-/

open Numeric

namespace NumericCli.Diagonal

/-- Runs `k` on the input, with the product of its data type (`&&` on booleans). -/
macro "withMul " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .bool => (tryAs Bool $a (($k : {α : Type} → [Storage α] → [HasDType α] → (α → α → α) → NDArray α →
      IO UInt32) (· && ·))).getD (reject "unreachable")
  | dt => withCreate dt fun α _ => (tryAs α $a (($k : {α : Type} → [Storage α] → [HasDType α] →
      (α → α → α) → NDArray α → IO UInt32) (· * ·))).getD (reject "unreachable") : IO UInt32))

/-- Parses the arguments `offset`, `axis1` and `axis2`. -/
def parseDiag (args : List String) : Option (Int × Int × Int) :=
  match args with
  | [o, a1, a2] => do return (← o.toInt?, ← a1.toInt?, ← a2.toInt?)
  | _ => none

/-- The operations of `Numeric.NDArray.Diagonal`. -/
def ops : List Op := [
  cli_anyUnary "diagonal" fun out x args => match parseDiag args with
    | some (o, a1, a2) => match x.diagonal? o a1 a2 with
      | some r => write out r
      | none => reject "invalid axes"
    | none => reject "bad arguments",
  Statistics.op1 "trace" fun a args => match args with
    | [o, a1, a2, dt] => do
      let some (o, a1, a2) := parseDiag [o, a1, a2] | .error "bad arguments"
      let some dt := Keywords.parseDType dt | .error s!"bad data type {dt}"
      a.trace? o a1 a2 dt
    | _ => .error "expected the arguments offset, axis1, axis2 and dtype",
  ⟨"diag", 1, fun out ins args => match ins, args with
    | [a], [k] => withZeroOne a fun x => do
      let some k := k.toInt? | reject s!"bad diagonal {k}"
      match x.diag? k with
      | some r => write out r
      | none => reject "diag of an array with neither 1 nor 2 axes"
    | _, _ => reject "expected one input and the diagonal"⟩,
  ⟨"outer", 2, fun out ins args => match ins, args with
    | [a, b], [] => withMul a fun mul x =>
      match sameTypeAs? x b with
      | some y => write out (NDArray.outerWith mul x y)
      | none => reject "inputs of different data types"
    | _, _ => reject "expected two inputs"⟩,
  cli_ordUnary "argwhere" fun out x args => match args with
    | [] => write out (toInt64 x.argwhere)
    | _ => reject "bad arguments"]

end NumericCli.Diagonal
