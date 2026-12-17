/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Sort
import NumericCli.Creation

/-!
# `numeric-cli`: `lexsort`, `resize` and `trim_zeros`

The operations of `Numeric.NDArray.Rearrange`. The keys of `lexsort` have the same data type; the
shape of `resize` is written `n1,n2,…` (empty for `()`).
-/

open Numeric

namespace NumericCli.Rearrange

/-- The operations of `Numeric.NDArray.Rearrange`. -/
def ops : List Op := [
  ⟨"lexsort", 0, fun out _ args => do
    let ins ← args.mapM fun (p : String) => AnyNDArray.load p
    match ins with
    | [] => reject "need at least one key"
    | a :: _ => withOrd a fun {α} _ _ => do
      let some keys := ins.mapM (HasDType.ofAny? (α := α)) | reject "keys of different data types"
      match NDArray.lexsort? keys with
      | some r => write out (toInt64 r)
      | none => reject "keys of different shapes"⟩,
  ⟨"resize", 1, fun out ins args => match ins, args with
    | [a], [s] => Creation.withZeroOne a fun x => do
      let some s := (if s.isEmpty then some [] else (s.splitOn ",").mapM String.toNat?)
        | reject s!"bad shape {s}"
      write out (x.resize s)
    | _, _ => reject "expected one input and the shape"⟩,
  ordUnary "trim_zeros" fun out x args => match args with
    | [trim] => match x.trimZeros? trim with
      | some r => write out r
      | none => reject s!"bad trim {trim}"
    | _ => reject "expected trim"]

end NumericCli.Rearrange
