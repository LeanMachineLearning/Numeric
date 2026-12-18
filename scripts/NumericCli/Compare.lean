/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Quantile

/-!
# `numeric-cli`: `isclose`, `allclose`, `array_equal`, `array_equiv`

The operations of `Numeric.NDArray.Compare`, on two arrays of the same data type. The tolerances are
written `f:B` (the `float64` with the bits `B`).
-/

open Numeric

namespace NumericCli.Compare

/-- The continuation of `withSame`. -/
abbrev SameCont :=
  {α β : Type} → [Storage α] → [BEq α] → [HasNaN α] → [IscloseType α β] → [NumOps β] →
    [CloseFloat β] → [Sub β] → [Add β] → [Mul β] → [LE β] → [DecidableLE β] → [BEq β] →
    NDArray α → NDArray α → IO UInt32

/-- Runs `k` on the arrays if they both have the data type of `α`. -/
@[specialize] def tryAs2 (α : Type) [Storage α] [HasDType α] (a b : AnyNDArray)
    (k : NDArray α → NDArray α → IO UInt32) : Option (IO UInt32) := do
  let x ← HasDType.ofAny? (α := α) a
  let y ← HasDType.ofAny? (α := α) b
  return k x y

/-- Runs `k` on two arrays of the same real data type. A macro, so that `k` is compiled for each data
type (see `withNum`). -/
macro "withSame " a:term:max b:term:max k:term : term => `((
  (tryAs2 Bool $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 Int8 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 Int16 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 Int32 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 Int64 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 UInt8 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 UInt16 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 UInt32 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 UInt64 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 Float32 $a $b (fun x y => (show SameCont from $k) x y) <|>
    tryAs2 Float $a $b (fun x y => (show SameCont from $k) x y)).getD
    (reject "expected two arrays of the same real data type") : IO UInt32))

/-- The operations of `Numeric.NDArray.Compare`. -/
def ops : List Op := [
  ⟨"isclose", 2, fun out ins args => match ins, args with
    | [a, b], [rtol, atol, en] => withSame a b fun {_ β} _ _ _ _ _ _ _ _ _ _ _ _ x y => do
      let some rtol := Quantile.parseFloat rtol | reject s!"bad rtol {rtol}"
      let some atol := Quantile.parseFloat atol | reject s!"bad atol {atol}"
      let some en := parseBool en | reject s!"bad flag {en}"
      match NDArray.isclose? (β := β) x y rtol atol en with
      | some r => write out r
      | none => reject "shapes do not broadcast together"
    | _, _ => reject "expected two inputs and rtol, atol, equal_nan"⟩,
  ⟨"allclose", 2, fun out ins args => match ins, args with
    | [a, b], [rtol, atol, en] => withSame a b fun {_ β} _ _ _ _ _ _ _ _ _ _ _ _ x y => do
      let some rtol := Quantile.parseFloat rtol | reject s!"bad rtol {rtol}"
      let some atol := Quantile.parseFloat atol | reject s!"bad atol {atol}"
      let some en := parseBool en | reject s!"bad flag {en}"
      match NDArray.allclose? (β := β) x y rtol atol en with
      | some r => write out (NDArray.scalar r)
      | none => reject "shapes do not broadcast together"
    | _, _ => reject "expected two inputs and rtol, atol, equal_nan"⟩,
  ⟨"array_equal", 2, fun out ins args => match ins, args with
    | [a, b], [en] => withSame a b fun x y => do
      let some en := parseBool en | reject s!"bad flag {en}"
      write out (NDArray.scalar (x.arrayEqual y en))
    | _, _ => reject "expected two inputs and equal_nan"⟩,
  ⟨"array_equiv", 2, fun out ins args => match ins, args with
    | [a, b], [] => withSame a b fun x y =>
      write out (NDArray.scalar (x.arrayEquiv y))
    | _, _ => reject "expected two inputs"⟩]

end NumericCli.Compare
