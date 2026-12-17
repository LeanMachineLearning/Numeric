/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Sort

/-!
# `numeric-cli`: `bincount` and `digitize`

The operations of `Numeric.NDArray.Histogram`. `bincount` accepts booleans and integers, its weights
any real data type; the two inputs of `digitize` have the same real data type.
-/

open Numeric

namespace NumericCli.Histogram

/-- Runs `k` on an array of booleans or integers. -/
def withIntegral (a : AnyNDArray) (k : {α : Type} → [Storage α] → [AsType α Int64] → NDArray α →
    IO UInt32) : IO UInt32 :=
  let r : Option (IO UInt32) := match a.dtype with
    | .bool => tryAs Bool a k | .int8 => tryAs Int8 a k | .int16 => tryAs Int16 a k
    | .int32 => tryAs Int32 a k | .int64 => tryAs Int64 a k | .uint8 => tryAs UInt8 a k
    | .uint16 => tryAs UInt16 a k | .uint32 => tryAs UInt32 a k | .uint64 => tryAs UInt64 a k
    | _ => none
  r.getD (reject s!"bincount of an array of data type {a.dtype.name}")

/-- Runs `k` on an array of a real data type, as `float64` weights. -/
def withWeights (a : AnyNDArray) (k : {β : Type} → [Storage β] → [AsType β Float] → NDArray β →
    IO UInt32) : IO UInt32 :=
  let r : Option (IO UInt32) := match a.dtype with
    | .bool => tryAs Bool a k | .int8 => tryAs Int8 a k | .int16 => tryAs Int16 a k
    | .int32 => tryAs Int32 a k | .int64 => tryAs Int64 a k | .uint8 => tryAs UInt8 a k
    | .uint16 => tryAs UInt16 a k | .uint32 => tryAs UInt32 a k | .uint64 => tryAs UInt64 a k
    | .float32 => tryAs Float32 a k | .float64 => tryAs Float a k
    | _ => none
  r.getD (reject s!"weights of data type {a.dtype.name}")

/-- The operations of `Numeric.NDArray.Histogram`. -/
def ops : List Op := [
  ⟨"bincount", 1, fun out ins args => match ins, args with
    | [a], [ml] => withIntegral a fun x => do
      let some ml := ml.toNat? | reject s!"bad minlength {ml}"
      match x.bincount? ml with
      | some r => write out (toInt64 r)
      | none => reject "x must be 1-dimensional and non-negative"
    | _, _ => reject "expected one input and minlength"⟩,
  ⟨"bincount_weights", 2, fun out ins args => match ins, args with
    | [a, w], [ml] => withIntegral a fun x => withWeights w fun y => do
      let some ml := ml.toNat? | reject s!"bad minlength {ml}"
      -- NumPy ignores the weights of an empty `x`, and counts in `int64`.
      if x.ndim = 1 ∧ x.toList.isEmpty then
        match x.bincount? ml with
        | some r => write out (toInt64 r)
        | none => reject "unreachable"
      else
      match x.bincountWeights? y ml with
      | some r => write out r
      | none => reject "invalid x or weights"
    | _, _ => reject "expected two inputs and minlength"⟩,
  ⟨"digitize", 2, fun out ins args => match ins, args with
    | [a, b], [right] =>
      let go (α : Type) [Storage α] [HasDType α] [SortOrder α] [AsType α Float] :
          Option (IO UInt32) := do
        let x ← HasDType.ofAny? (α := α) a
        let bins ← HasDType.ofAny? (α := α) b
        return do
          let some right := parseBool right | reject s!"bad flag {right}"
          match x.digitize? bins right with
          | some r => write out (toInt64 r)
          | none => reject "bins must be 1-dimensional and monotonic"
      let r := match a.dtype with
        | .bool => go Bool | .int8 => go Int8 | .int16 => go Int16 | .int32 => go Int32
        | .int64 => go Int64 | .uint8 => go UInt8 | .uint16 => go UInt16 | .uint32 => go UInt32
        | .uint64 => go UInt64 | .float32 => go Float32 | .float64 => go Float | _ => none
      r.getD (reject "expected two arrays of the same real data type")
    | _, _ => reject "expected two inputs and right"⟩]

end NumericCli.Histogram
