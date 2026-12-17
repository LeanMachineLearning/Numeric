/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Join

/-!
# `numeric-cli`: `put`, `place` and `ix_`

The operations of `Numeric.NDArray.Assign`. The positions of `put` are written `i1,i2,…` (empty for
none); its values, and those of `place`, have the data type of the array.
-/

open Numeric

namespace NumericCli.Assign

/-- Parses a mode of `put`. -/
def parseMode : String → Option PutMode
  | "raise" => some .raise
  | "wrap" => some .wrap
  | "clip" => some .clip
  | _ => none

/-- The operations of `Numeric.NDArray.Assign`. -/
def ops : List Op := [
  ⟨"put", 2, fun out ins args => match ins, args with
    | [a, v], [ind, mode] => withAny a fun {α} _ _ x => do
      let some ind := (if ind.isEmpty then some [] else (ind.splitOn ",").mapM String.toInt?)
        | reject s!"bad positions {ind}"
      let some mode := parseMode mode | reject s!"bad mode {mode}"
      let some y := HasDType.ofAny? (α := α) v | reject "values of another data type"
      match x.put? ind y mode with
      | some r => write out r
      | none => reject "position out of range"
    | _, _ => reject "expected two inputs, the positions and the mode"⟩,
  ⟨"place", 3, fun out ins args => match ins, args with
    | [a, m, v], [] => withAny a fun {α} _ _ x => do
      let some mask := HasDType.ofAny? (α := Bool) m | reject "the mask must be Boolean"
      let some y := HasDType.ofAny? (α := α) v | reject "values of another data type"
      match x.place? mask y with
      | some r => write out r
      | none => reject "mask of another size, or no values"
    | _, _ => reject "expected three inputs"⟩,
  ⟨"ix_", 0, fun out _ args => do
    let ins ← args.mapM fun (p : String) => AnyNDArray.load p
    match AnyNDArray.ix? ins with
    | some rs => do
      for (r, k) in rs.zipIdx do
        r.save s!"{out}_{k}.npy"
      return 0
    | none => reject "arrays must be 1-dimensional"⟩]

end NumericCli.Assign
