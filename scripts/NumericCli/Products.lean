/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Statistics

/-!
# `numeric-cli`: `dot`, `inner`, `vdot` and `kron`

The operations of `Numeric.NDArray.Products`, on two arrays of the same numeric data type, real or
complex.
-/

open Numeric NumericCli.Elementwise

namespace NumericCli.Products

/-- A product of two arrays of the same element type. -/
@[specialize] def runProduct {α : Type} [Storage α] [HasDType α] [Add α] [Mul α] [Zero α] [Conjugate α]
    (f : NDArray α → NDArray α → Option (NDArray α)) (x : NDArray α) (b : AnyNDArray) : Result := do
  let y ← castLike x b
  match f x y with
  | some c => ok c
  | none => .error s!"shapes {x.shape} and {y.shape} do not fit"

/-- A product of two arrays of the same numeric data type, real or complex. -/
macro "cli_productOp " name:term:max f:term : term =>
  `((
  ⟨$name, 2, fun out ins args => match ins, args with
    | [a, b], [] => finish out <|
      withNumeric a (fun x => runProduct $f x b) (fun x => runProduct $f x b)
    | _, _ => reject "expected two inputs"⟩ : Op))

/-- The operations of `Numeric.NDArray.Products`. -/
def ops : List Op := [
  cli_productOp "dot" fun x y => x.dot? y,
  cli_productOp "inner" fun x y => x.inner? y,
  cli_productOp "vdot" fun x y => x.vdot? y,
  cli_productOp "kron" fun x y => some (x.kron y)]

end NumericCli.Products
