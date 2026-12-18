/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Join

/-!
# `numeric-cli`: splitting, stacking and axes

The operations of `Numeric.NDArray.Split` (`split`, `array_split`, `hsplit`, `vsplit`, `dsplit`) and
of `Numeric.NDArray.Dims` (`atleast_1d`, `atleast_2d`, `atleast_3d`, `ravel`, `swapaxes`, `vstack`,
`hstack`, `dstack`, `column_stack`).

The sections of a split are written `n:S` for `S` sections and `p:P1,P2,…` for division points (`p:`
for none).
-/

open Numeric

namespace NumericCli.Split

/-- Parses the sections of a split. -/
def parseSections (s : String) : Option Sections :=
  if s.startsWith "n:" then (s.drop 2).toNat?.map .count
  else if s.startsWith "p:" then
    let body := (s.drop 2).toString
    if body.isEmpty then some (.points [])
    else (body.splitOn ",").mapM String.toInt? |>.map .points
  else none

/-- A split with the given sections, then the list of pieces. -/
macro "cli_splitOp " name:term:max nargs:term:max f:term : term =>
  `((
  cli_anyUnary $name fun out x args => match args with
    | sec :: rest => do
      let some sec := parseSections sec | reject s!"bad sections {sec}"
      if rest.length + 1 ≠ $nargs then reject "bad arguments" else
      match ($f : {α : Type} → [Storage α] → NDArray α → Sections → List String →
        Option (List (NDArray α))) x sec rest with
      | some cs => writeList out cs
      | none => reject "invalid split"
    | [] => reject "bad arguments" : Op))

/-- A stacking of a list of arrays. -/
macro "cli_stackOp " name:term:max f:term : term =>
  `((
  cli_listOp $name 0 fun out xs _ =>
    match ($f : {α : Type} → [Storage α] → List (NDArray α) → Option (NDArray α)) xs with
    | some r => write out r
    | none => reject "invalid arrays" : Op))

/-- The operations of `Numeric.NDArray.Split` and `Numeric.NDArray.Dims`. -/
def ops : List Op := [
  cli_splitOp "split" 2 fun x sec rest => match rest with
    | [axis] => axis.toInt?.bind fun ax => x.split? sec ax
    | _ => none,
  cli_splitOp "array_split" 2 fun x sec rest => match rest with
    | [axis] => axis.toInt?.bind fun ax => x.arraySplit? sec ax
    | _ => none,
  cli_splitOp "hsplit" 1 fun x sec _ => x.hsplit? sec,
  cli_splitOp "vsplit" 1 fun x sec _ => x.vsplit? sec,
  cli_splitOp "dsplit" 1 fun x sec _ => x.dsplit? sec,
  cli_anyUnary "atleast_1d" fun out x _ => write out x.atLeast1d,
  cli_anyUnary "atleast_2d" fun out x _ => write out x.atLeast2d,
  cli_anyUnary "atleast_3d" fun out x _ => write out x.atLeast3d,
  cli_anyUnary "ravel" fun out x _ => write out x.ravel,
  cli_anyUnary "swapaxes" fun out x args => match args with
    | [a1, a2] => do
      let some a1 := a1.toInt? | reject s!"bad axis {a1}"
      let some a2 := a2.toInt? | reject s!"bad axis {a2}"
      match x.swapaxes? a1 a2 with
      | some r => write out r
      | none => reject "axis out of range"
    | _ => reject "bad arguments",
  cli_stackOp "vstack" NDArray.vstack?,
  cli_stackOp "hstack" NDArray.hstack?,
  cli_stackOp "dstack" NDArray.dstack?,
  cli_stackOp "column_stack" NDArray.columnStack?]

end NumericCli.Split
