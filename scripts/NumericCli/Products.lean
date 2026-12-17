/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Statistics

/-!
# `numeric-cli`: `dot`, `inner`, `vdot` and `kron`

The operations of `Numeric.NDArray.Products`, on two arrays of the same real numeric data type.
-/

open Numeric NumericCli.Elementwise

namespace NumericCli.Products

/-- A product of two arrays of the same real numeric data type. -/
def productOp (name : String)
    (f : {α : Type} → [CliReal α] → NDArray α → NDArray α → Option (NDArray α)) : Op :=
  ⟨name, 2, fun out ins args => match ins, args with
    | [a, b], [] => finish out do
      Elementwise.withReal a fun x => do
        let y ← castLike x b
        match f x y with
        | some c => ok c
        | none => .error s!"shapes {x.shape} and {y.shape} do not fit"
    | _, _ => reject "expected two inputs"⟩

/-- The operations of `Numeric.NDArray.Products`. -/
def ops : List Op := [
  productOp "dot" fun x y => x.dot? y,
  productOp "inner" fun x y => x.inner? y,
  productOp "vdot" fun x y => x.vdot? y,
  productOp "kron" fun x y => some (x.kron y)]

end NumericCli.Products
