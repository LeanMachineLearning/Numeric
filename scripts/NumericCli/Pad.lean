/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Join

/-!
# `numeric-cli`: `pad`

The operation of `Numeric.NDArray.Pad`: inputs the array and a 0-dimensional array of the same data
type (the value of the mode `constant`), arguments the widths `b0:e0,b1:e1,…` and the mode.
-/

open Numeric

namespace NumericCli.Pad

/-- Parses the widths `b0:e0,b1:e1,…` (empty for none). -/
def parseWidths (s : String) : Option (List (Nat × Nat)) :=
  if s.isEmpty then some []
  else (s.splitOn ",").mapM fun p => match p.splitOn ":" with
    | [b, e] => do return (← b.toNat?, ← e.toNat?)
    | _ => none

/-- Parses a mode. -/
def parseMode : String → Option PadMode
  | "constant" => some .constant
  | "edge" => some .edge
  | "reflect" => some .reflect
  | "symmetric" => some .symmetric
  | "wrap" => some .wrap
  | _ => none

/-- The operations of `Numeric.NDArray.Pad`. -/
def ops : List Op := [
  ⟨"pad", 2, fun out ins args => match ins, args with
    | [a, c], [widths, mode] => withAny a fun {α} _ _ x => do
      let some widths := parseWidths widths | reject s!"bad widths {widths}"
      let some mode := parseMode mode | reject s!"bad mode {mode}"
      let some cv := HasDType.ofAny? (α := α) c | reject "the constant has another data type"
      if h : 0 < Storage.size cv.buf then
        match x.pad? widths mode (Storage.get cv.buf 0 h) with
        | some r => write out r
        | none => reject "invalid widths"
      else reject "empty constant"
    | _, _ => reject "expected two inputs and the arguments widths and mode"⟩]

end NumericCli.Pad
