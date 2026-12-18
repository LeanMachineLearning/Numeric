/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Keywords
import NumericCli.Sort

/-!
# `numeric-cli`: statistics that ignore NaNs, and `ptp`

The operations of `Numeric.NDArray.NanStats`.
-/

open Numeric

namespace NumericCli.NanStats

/-- Runs `k` on the input, of a boolean, integer or real floating-point data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withRealNaN " a:term:max k:term : term => `((
  let r : Option (IO UInt32) := match ($a : AnyNDArray).dtype with
    | .bool => tryAs Bool $a $k
    | .int8 => tryAs Int8 $a $k
    | .int16 => tryAs Int16 $a $k
    | .int32 => tryAs Int32 $a $k
    | .int64 => tryAs Int64 $a $k
    | .uint8 => tryAs UInt8 $a $k
    | .uint16 => tryAs UInt16 $a $k
    | .uint32 => tryAs UInt32 $a $k
    | .uint64 => tryAs UInt64 $a $k
    | .float32 => tryAs Float32 $a $k
    | .float64 => tryAs Float $a $k
    | _ => none
  r.getD (reject s!"unsupported data type {($a : AnyNDArray).dtype.name}") : IO UInt32))

/-- A reduction along axes with `keepdims`. -/
macro "cli_axesOp " name:term:max f:term : term =>
  `((
  ⟨$name, 1, fun out ins args => match ins, args with
    | [a], [axes, keepdims] => withRealNaN a fun x => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      match ($f : {α : Type} → [Storage α] → [HasDType α] → [LE α] → [DecidableLE α] → [LT α] →
        [DecidableLT α] → [BEq α] → [HasNaN α] → [NanTo α] → [Inhabited α] → NDArray α →
        Option (List Int) → Bool → Option (NDArray α)) x axes keepdims with
      | some r => write out r
      | none => reject "invalid axes, empty fibers or unsupported entries"
    | _, _ => reject "expected one input and the arguments axes and keepdims"⟩ : Op))

/-- An arg-reduction along an axis with `keepdims`. -/
macro "cli_argOp " name:term:max f:term : term =>
  `((
  ⟨$name, 1, fun out ins args => match ins, args with
    | [a], [axis, keepdims] => withRealNaN a fun x => do
      let some axis := Statistics.parseAxis? axis | reject s!"bad axis {axis}"
      let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
      match ($f : {α : Type} → [Storage α] → [HasDType α] → [LE α] → [DecidableLE α] → [LT α] →
        [DecidableLT α] → [BEq α] → [HasNaN α] → [NanTo α] → [Inhabited α] → NDArray α →
        Option Int → Bool → Option (NDArray Nat)) x axis keepdims with
      | some r => write out (toInt64 r)
      | none => reject "invalid axis, empty fibers or a fiber of NaNs"
    | _, _ => reject "expected one input and the arguments axis and keepdims"⟩ : Op))

/-- A cumulative operation with `axis` and `dtype`. -/
def cumOp (name : String) (f : AnyNDArray → Option Int → Option DType → Except String AnyNDArray) : Op :=
  Statistics.op1 name fun a args => match args with
    | [axis, dtype] => do
      let some axis := Statistics.parseAxis? axis | .error s!"bad axis {axis}"
      let some dtype := Keywords.parseDType dtype | .error s!"bad data type {dtype}"
      f a axis dtype
    | _ => .error "expected the arguments axis and dtype"

/-- `nanmean` on an array of any real data type. -/
def nanmeanOp : Op :=
  ⟨"nanmean", 1, fun out ins args => match ins, args with
    | [a], [axes, keepdims] =>
      let go (α : Type) [Storage α] [HasDType α] {β : Type} [Storage β] [HasDType β]
          [NanMeanOps α β] : Option (IO UInt32) := (HasDType.ofAny? (α := α) a).map fun x => do
        let some axes := parseAxes axes | reject s!"bad axes {axes}"
        let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
        match (x.nanmean? axes keepdims : Option (NDArray β)) with
        | some r => write out r
        | none => reject s!"invalid axes {axes}"
      let r := match a.dtype with
        | .bool => go Bool | .int8 => go Int8 | .int16 => go Int16 | .int32 => go Int32
        | .int64 => go Int64 | .uint8 => go UInt8 | .uint16 => go UInt16 | .uint32 => go UInt32
        | .uint64 => go UInt64 | .float32 => go Float32 | .float64 => go Float | _ => none
      r.getD (reject s!"nanmean of an array of data type {a.dtype.name}")
    | _, _ => reject "expected one input and the arguments axes and keepdims"⟩

/-- The operations of `Numeric.NDArray.NanStats`. -/
def ops : List Op := [
  nanmeanOp,
  Keywords.reduceOp "nansum" fun a axes keepdims dtype => a.nansum? axes keepdims dtype,
  Keywords.reduceOp "nanprod" fun a axes keepdims dtype => a.nanprod? axes keepdims dtype,
  cumOp "nancumsum" fun a axis dtype => a.nancumsum? axis dtype,
  cumOp "nancumprod" fun a axis dtype => a.nancumprod? axis dtype,
  cli_axesOp "nanmax" fun x axes keepdims => x.nanmax? axes keepdims,
  cli_axesOp "nanmin" fun x axes keepdims => x.nanmin? axes keepdims,
  cli_argOp "nanargmax" fun x axis keepdims => x.nanargmax? axis keepdims,
  cli_argOp "nanargmin" fun x axis keepdims => x.nanargmin? axis keepdims,
  ⟨"ptp", 1, fun out ins args => match ins, args with
    | [a], [axes, keepdims] =>
      let go (α : Type) [Storage α] [HasDType α] [LT α] [DecidableLT α] [BEq α] [Inhabited α]
          [Sub α] : Option (IO UInt32) := (HasDType.ofAny? (α := α) a).map fun x => do
        let some axes := parseAxes axes | reject s!"bad axes {axes}"
        let some keepdims := parseBool keepdims | reject s!"bad flag {keepdims}"
        match x.ptp? axes keepdims with
        | some r => write out r
        | none => reject "invalid axes or empty fibers"
      let r := match a.dtype with
        | .int8 => go Int8 | .int16 => go Int16 | .int32 => go Int32 | .int64 => go Int64
        | .uint8 => go UInt8 | .uint16 => go UInt16 | .uint32 => go UInt32 | .uint64 => go UInt64
        | .float32 => go Float32 | .float64 => go Float | _ => none
      r.getD (reject s!"ptp of an array of data type {a.dtype.name}")
    | _, _ => reject "expected one input and the arguments axes and keepdims"⟩]

end NumericCli.NanStats
