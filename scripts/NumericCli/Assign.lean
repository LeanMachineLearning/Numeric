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

/-- Parses the bytes of `i1,i2,…` from position `i`: integers made of an optional `-` and digits.
`cur` is the value of the digits read so far, `digits` whether there were any. -/
def parseIntsFrom (b : ByteArray) (i : Nat) (acc : Array Int) (cur : Nat) (neg digits : Bool) :
    Option (Array Int) :=
  if h : i < b.size then
    let c := b[i]
    if c == 44 then -- `,`
      if digits then
        parseIntsFrom b (i + 1) (acc.push (if neg then -(cur : Int) else cur)) 0 false false
      else none
    else if c == 45 then -- `-`
      if digits || neg then none else parseIntsFrom b (i + 1) acc cur true false
    else if 48 ≤ c && c ≤ 57 then parseIntsFrom b (i + 1) acc (cur * 10 + (c - 48).toNat) neg true
    else none
  else if digits then some (acc.push (if neg then -(cur : Int) else cur)) else none
termination_by b.size - i

/-- Parses the positions `i1,i2,…` of `put` (empty for none). Integers made of an optional `-` and
digits are read in one pass over the bytes, about ten times faster than `String.splitOn` and
`String.toInt?` (0.25 µs per position), which parse the other forms. -/
def parsePositions (s : String) : Option (List Int) :=
  if s.isEmpty then some []
  else match parseIntsFrom s.toUTF8 0 #[] 0 false false with
    | some xs => some xs.toList
    | none => (s.splitOn ",").mapM String.toInt?

/-- The operations of `Numeric.NDArray.Assign`. -/
def ops : List Op := [
  ⟨"put", 2, fun out ins args => match ins, args with
    | [a, v], [ind, mode] => withArray a fun x => do
      let some ind := parsePositions ind | reject s!"bad positions {ind}"
      let some mode := parseMode mode | reject s!"bad mode {mode}"
      let some y := sameTypeAs? x v | reject "values of another data type"
      match x.put? ind y mode with
      | some r => write out r
      | none => reject "position out of range"
    | _, _ => reject "expected two inputs, the positions and the mode"⟩,
  ⟨"place", 3, fun out ins args => match ins, args with
    | [a, m, v], [] => withArray a fun x => do
      let some mask := HasDType.ofAny? (α := Bool) m | reject "the mask must be Boolean"
      let some y := sameTypeAs? x v | reject "values of another data type"
      match x.place? mask y with
      | some r => write out r
      | none => reject "mask of another size, or no values"
    | _, _ => reject "expected three inputs"⟩,
  ⟨"ix_", 0, fun out _ args => do
    let ins ← args.mapM fun (p : String) => loadArray p
    match AnyNDArray.ix? ins with
    | some rs => do
      for (r, k) in rs.zipIdx do
        (out.part k).saveAny r
      return 0
    | none => reject "arrays must be 1-dimensional"⟩]

end NumericCli.Assign
