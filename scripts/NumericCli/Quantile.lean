/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Sort

/-!
# `numeric-cli`: `median`, `quantile` and `percentile`

The operations of `Numeric.NDArray.Quantile`. The argument `q` is written `f:B`, for the `float64`
whose bits are the unsigned integer `B`, so that it passes exactly.
-/

open Numeric

namespace NumericCli.Quantile

/-- The continuation of `withMedian`. -/
abbrev MedianCont :=
  {α β : Type} → [Storage α] → [SortOrder α] → [Storage β] → [HasDType β] → [MedianOps α β] →
    NDArray α → IO UInt32

/-- The continuation of `withQuantile`. -/
abbrev QuantileCont :=
  {α β : Type} → [Storage α] → [SortOrder α] → [Storage β] → [HasDType β] → [QuantileOps α β] →
    NDArray α → IO UInt32

/-- `k` at the types `α` and `β`. Inlined, so that `withMedian` compiles a copy of `k` for each data
type. -/
@[inline] def MedianCont.run (α β : Type) [Storage α] [SortOrder α] [Storage β] [HasDType β]
    [MedianOps α β] (k : MedianCont) (x : NDArray α) : IO UInt32 :=
  k x

/-- `k` at the types `α` and `β`, as `MedianCont.run`. -/
@[inline] def QuantileCont.run (α β : Type) [Storage α] [SortOrder α] [Storage β] [HasDType β]
    [QuantileOps α β] (k : QuantileCont) (x : NDArray α) : IO UInt32 :=
  k x

/-- Runs `k` on an array of any real data type, with its median arithmetic. A macro, so that `k` is
compiled for each data type (see `withNum`). -/
macro "withMedian " a:term:max k:term : term => `((
  (tryAs Bool $a (MedianCont.run Bool Float $k) <|>
    tryAs Int8 $a (MedianCont.run Int8 Float $k) <|>
    tryAs Int16 $a (MedianCont.run Int16 Float $k) <|>
    tryAs Int32 $a (MedianCont.run Int32 Float $k) <|>
    tryAs Int64 $a (MedianCont.run Int64 Float $k) <|>
    tryAs UInt8 $a (MedianCont.run UInt8 Float $k) <|>
    tryAs UInt16 $a (MedianCont.run UInt16 Float $k) <|>
    tryAs UInt32 $a (MedianCont.run UInt32 Float $k) <|>
    tryAs UInt64 $a (MedianCont.run UInt64 Float $k) <|>
    tryAs Float32 $a (MedianCont.run Float32 Float32 $k) <|>
    tryAs Float $a (MedianCont.run Float Float $k)).getD
    (reject s!"median of an array of data type {($a : AnyNDArray).dtype.name}") : IO UInt32))

/-- Runs `k` on an array of a real numeric data type, with its quantile arithmetic. A macro, as
`withMedian`. -/
macro "withQuantile " a:term:max k:term : term => `((
  (tryAs Int8 $a (QuantileCont.run Int8 Float $k) <|>
    tryAs Int16 $a (QuantileCont.run Int16 Float $k) <|>
    tryAs Int32 $a (QuantileCont.run Int32 Float $k) <|>
    tryAs Int64 $a (QuantileCont.run Int64 Float $k) <|>
    tryAs UInt8 $a (QuantileCont.run UInt8 Float $k) <|>
    tryAs UInt16 $a (QuantileCont.run UInt16 Float $k) <|>
    tryAs UInt32 $a (QuantileCont.run UInt32 Float $k) <|>
    tryAs UInt64 $a (QuantileCont.run UInt64 Float $k) <|>
    tryAs Float32 $a (QuantileCont.run Float32 Float32 $k) <|>
    tryAs Float $a (QuantileCont.run Float Float $k)).getD
    (reject s!"quantile of an array of data type {($a : AnyNDArray).dtype.name}") : IO UInt32))

/-- Parses `f:B`, the `float64` with the bits `B`. -/
def parseFloat (s : String) : Option Float :=
  if s.startsWith "f:" then (s.drop 2).toString.toNat?.map fun b => Float.ofBits b.toUInt64
  else none

/-- The type of the function of `cli_quantileOp`. -/
abbrev QuantileFn :=
  {α β : Type} → [Storage α] → [SortOrder α] → [Storage β] → [QuantileOps α β] →
    NDArray α → Float → Option (List Int) → Bool → Option (NDArray β)

/-- A quantile operation: arguments `q`, `axes` and `keepdims`. A macro, so that `f` is compiled for
each data type (see `withNum`). -/
macro "cli_quantileOp " name:term:max f:term : term => `((
  ⟨$name, 1, fun out ins args => match ins, args with
    | [a], [q, axes, keepdims] =>
      -- NumPy's `nanquantile` of an empty boolean array is NaN (its shortcut for empty arrays runs
      -- before the arithmetic that rejects booleans): the `nanmedian` of the empty array.
      if ($name : String).startsWith "nan" && a.dtype == .bool && a.shape.size == 0 then
        withMedian a fun {α β} _ _ _ _ _ (x : NDArray α) => do
          let some q := parseFloat q | reject s!"bad quantile {q}"
          let q := if ($name : String) == "nanpercentile" then q / 100 else q
          let some axes := parseAxes axes | reject s!"bad axes {axes}"
          let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
          if !validQuantile q then reject "invalid quantile" else
          match (x.nanmedian? axes keepdims : Option (NDArray β)) with
          | some r => write out r
          | none => reject s!"invalid axes {axes}"
      else
      withQuantile a fun {α β} _ _ _ _ _ (x : NDArray α) => do
      let some q := parseFloat q | reject s!"bad quantile {q}"
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      match ((show QuantileFn from $f) x q axes keepdims : Option (NDArray β)) with
      | some r => write out r
      | none => reject "invalid quantile or axes, or no entries"
    | _, _ => reject "expected one input and the arguments q, axes and keepdims"⟩ : Op))

/-- The type of the function of `cli_medianOp`. -/
abbrev MedianFn :=
  {α β : Type} → [Storage α] → [SortOrder α] → [Storage β] → [MedianOps α β] →
    NDArray α → Option (List Int) → Bool → Option (NDArray β)

/-- A median operation: arguments `axes` and `keepdims`. A macro, so that `f` is compiled for each
data type (see `withNum`). -/
macro "cli_medianOp " name:term:max f:term : term => `((
  ⟨$name, 1, fun out ins args => match ins, args with
    | [a], [axesArg, keepdims] => withMedian a fun {α β} _ _ _ _ _ (x : NDArray α) => do
      let some axes := parseAxes axesArg | reject s!"bad axes {axesArg}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      -- The message shows the argument as given: interpolating the parsed axes would specialize
      -- this continuation on their `ToString` instances first, and so not on the data type.
      match ((show MedianFn from $f) x axes keepdims : Option (NDArray β)) with
      | some r => write out r
      | none => reject s!"invalid axes {axesArg}"
    | _, _ => reject "expected one input and the arguments axes and keepdims"⟩ : Op))

/-- The operations of `Numeric.NDArray.Quantile`. -/
def ops : List Op := [
  cli_medianOp "median" fun x axes keepdims => x.median? axes keepdims,
  cli_medianOp "nanmedian" fun x axes keepdims => x.nanmedian? axes keepdims,
  cli_quantileOp "quantile" fun x q axes keepdims => x.quantile? q axes keepdims,
  cli_quantileOp "percentile" fun x q axes keepdims => x.percentile? q axes keepdims,
  cli_quantileOp "nanquantile" fun x q axes keepdims => x.nanquantile? q axes keepdims,
  cli_quantileOp "nanpercentile" fun x q axes keepdims => x.nanpercentile? q axes keepdims]

end NumericCli.Quantile
