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

/-- Runs `k` on an array of any real data type, with its median arithmetic. -/
def withMedian (a : AnyNDArray) (k : MedianCont) : IO UInt32 :=
  let r : Option (IO UInt32) := match a.dtype with
    | .bool => tryAs Bool a (k (α := Bool) (β := Float))
    | .int8 => tryAs Int8 a (k (α := Int8) (β := Float))
    | .int16 => tryAs Int16 a (k (α := Int16) (β := Float))
    | .int32 => tryAs Int32 a (k (α := Int32) (β := Float))
    | .int64 => tryAs Int64 a (k (α := Int64) (β := Float))
    | .uint8 => tryAs UInt8 a (k (α := UInt8) (β := Float))
    | .uint16 => tryAs UInt16 a (k (α := UInt16) (β := Float))
    | .uint32 => tryAs UInt32 a (k (α := UInt32) (β := Float))
    | .uint64 => tryAs UInt64 a (k (α := UInt64) (β := Float))
    | .float32 => tryAs Float32 a (k (α := Float32) (β := Float32))
    | .float64 => tryAs Float a (k (α := Float) (β := Float))
    | _ => none
  r.getD (reject s!"median of an array of data type {a.dtype.name}")

/-- Runs `k` on an array of a real numeric data type, with its quantile arithmetic. -/
def withQuantile (a : AnyNDArray) (k : QuantileCont) : IO UInt32 :=
  let r : Option (IO UInt32) := match a.dtype with
    | .int8 => tryAs Int8 a (k (α := Int8) (β := Float))
    | .int16 => tryAs Int16 a (k (α := Int16) (β := Float))
    | .int32 => tryAs Int32 a (k (α := Int32) (β := Float))
    | .int64 => tryAs Int64 a (k (α := Int64) (β := Float))
    | .uint8 => tryAs UInt8 a (k (α := UInt8) (β := Float))
    | .uint16 => tryAs UInt16 a (k (α := UInt16) (β := Float))
    | .uint32 => tryAs UInt32 a (k (α := UInt32) (β := Float))
    | .uint64 => tryAs UInt64 a (k (α := UInt64) (β := Float))
    | .float32 => tryAs Float32 a (k (α := Float32) (β := Float32))
    | .float64 => tryAs Float a (k (α := Float) (β := Float))
    | _ => none
  r.getD (reject s!"quantile of an array of data type {a.dtype.name}")

/-- Parses `f:B`, the `float64` with the bits `B`. -/
def parseFloat (s : String) : Option Float :=
  if s.startsWith "f:" then (s.drop 2).toString.toNat?.map fun b => Float.ofBits b.toUInt64
  else none

/-- A quantile operation: arguments `q`, `axes` and `keepdims`. -/
def quantileOp (name : String)
    (f : {α β : Type} → [Storage α] → [SortOrder α] → [Storage β] → [QuantileOps α β] →
      NDArray α → Float → Option (List Int) → Bool → Option (NDArray β)) : Op :=
  ⟨name, 1, fun out ins args => match ins, args with
    | [a], [q, axes, keepdims] =>
      -- NumPy's `nanquantile` of an empty boolean array is NaN (its shortcut for empty arrays runs
      -- before the arithmetic that rejects booleans): the `nanmedian` of the empty array.
      if name.startsWith "nan" && a.dtype == .bool && a.shape.size == 0 then
        withMedian a fun {α β} _ _ _ _ _ (x : NDArray α) => do
          let some q := parseFloat q | reject s!"bad quantile {q}"
          let q := if name == "nanpercentile" then q / 100 else q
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
      match (f x q axes keepdims : Option (NDArray β)) with
      | some r => write out r
      | none => reject "invalid quantile or axes, or no entries"
    | _, _ => reject "expected one input and the arguments q, axes and keepdims"⟩

/-- The operations of `Numeric.NDArray.Quantile`. -/
def ops : List Op := [
  ⟨"median", 1, fun out ins args => match ins, args with
    | [a], [axes, keepdims] => withMedian a fun {α β} _ _ _ _ _ (x : NDArray α) => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      match (x.median? axes keepdims : Option (NDArray β)) with
      | some r => write out r
      | none => reject s!"invalid axes {axes}"
    | _, _ => reject "expected one input and the arguments axes and keepdims"⟩,
  ⟨"nanmedian", 1, fun out ins args => match ins, args with
    | [a], [axes, keepdims] => withMedian a fun {α β} _ _ _ _ _ (x : NDArray α) => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      match (x.nanmedian? axes keepdims : Option (NDArray β)) with
      | some r => write out r
      | none => reject s!"invalid axes {axes}"
    | _, _ => reject "expected one input and the arguments axes and keepdims"⟩,
  quantileOp "quantile" fun x q axes keepdims => x.quantile? q axes keepdims,
  quantileOp "percentile" fun x q axes keepdims => x.percentile? q axes keepdims,
  quantileOp "nanquantile" fun x q axes keepdims => x.nanquantile? q axes keepdims,
  quantileOp "nanpercentile" fun x q axes keepdims => x.nanpercentile? q axes keepdims]

end NumericCli.Quantile
