/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Join

/-!
# `numeric-cli`: `append` and `delete`

The operations of `Numeric.NDArray.Edit`. The positions of `delete` are written `i1,i2,…` (empty for
none), or `m:TF…` for a Boolean mask; the axis is an integer or `none`.
-/

open Numeric

namespace NumericCli.Edit

/-- The operations of `Numeric.NDArray.Edit`. -/
def ops : List Op := [
  Join.listOp "append" 1 fun out xs args => match xs, args with
    | [a, v], [axis] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      match a.append? v axis with
      | some r => write out r
      | none => reject "arrays that do not concatenate"
    | _, _ => reject "expected two arrays and the axis",
  anyUnary "delete" fun out x args => match args with
    | [obj, axis] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      let r := if obj.startsWith "m:" then
          x.deleteMask? ((obj.drop 2).toString.toList.map (· == 'T')) axis
        else if obj.isEmpty then x.delete? [] axis
        else match (obj.splitOn ",").mapM String.toInt? with
          | some is => x.delete? is axis
          | none => none
      match r with
      | some r => write out r
      | none => reject "invalid positions or axis"
    | _ => reject "expected the positions and the axis"]

end NumericCli.Edit
