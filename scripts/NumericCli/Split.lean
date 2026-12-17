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
def splitOp (name : String) (nargs : Nat)
    (f : {α : Type} → [Storage α] → NDArray α → Sections → List String → Option (List (NDArray α))) :
    Op :=
  anyUnary name fun out x args => match args with
    | sec :: rest => do
      let some sec := parseSections sec | reject s!"bad sections {sec}"
      if rest.length + 1 ≠ nargs then reject "bad arguments" else
      match f x sec rest with
      | some cs => writeList out cs
      | none => reject "invalid split"
    | [] => reject "bad arguments"

/-- A stacking of a list of arrays. -/
def stackOp (name : String)
    (f : {α : Type} → [Storage α] → List (NDArray α) → Option (NDArray α)) : Op :=
  Join.listOp name 0 fun out xs _ => match f xs with
    | some r => write out r
    | none => reject "invalid arrays"

/-- The operations of `Numeric.NDArray.Split` and `Numeric.NDArray.Dims`. -/
def ops : List Op := [
  splitOp "split" 2 fun x sec rest => match rest with
    | [axis] => axis.toInt?.bind fun ax => x.split? sec ax
    | _ => none,
  splitOp "array_split" 2 fun x sec rest => match rest with
    | [axis] => axis.toInt?.bind fun ax => x.arraySplit? sec ax
    | _ => none,
  splitOp "hsplit" 1 fun x sec _ => x.hsplit? sec,
  splitOp "vsplit" 1 fun x sec _ => x.vsplit? sec,
  splitOp "dsplit" 1 fun x sec _ => x.dsplit? sec,
  anyUnary "atleast_1d" fun out x _ => write out x.atleast1d,
  anyUnary "atleast_2d" fun out x _ => write out x.atleast2d,
  anyUnary "atleast_3d" fun out x _ => write out x.atleast3d,
  anyUnary "ravel" fun out x _ => write out x.ravel,
  anyUnary "swapaxes" fun out x args => match args with
    | [a1, a2] => do
      let some a1 := a1.toInt? | reject s!"bad axis {a1}"
      let some a2 := a2.toInt? | reject s!"bad axis {a2}"
      match x.swapaxes? a1 a2 with
      | some r => write out r
      | none => reject "axis out of range"
    | _ => reject "bad arguments",
  stackOp "vstack" NDArray.vstack?,
  stackOp "hstack" NDArray.hstack?,
  stackOp "dstack" NDArray.dstack?,
  stackOp "column_stack" NDArray.columnStack?]

end NumericCli.Split
