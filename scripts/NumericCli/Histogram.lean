/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import NumericCli.Sort

/-!
# `numeric-cli`: `bincount`, `digitize` and `histogram`

The operations of `Numeric.NDArray.Histogram`. `bincount` accepts booleans and integers, its weights
any real data type; the two inputs of `digitize` have the same real data type. `histogram` takes
`float64` or integer entries, optionally `float64` weights, the number of bins and the range
(`none`, or `f:B1,f:B2` with the bits of two `float64`).
-/

open Numeric

namespace NumericCli.Histogram

/-- Runs `k` on the input, of a boolean or integer data type. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withIntegral " a:term:max k:term : term => `((
  let r : Option (IO UInt32) := match ($a : AnyNDArray).dtype with
    | .bool => tryAs Bool $a $k | .int8 => tryAs Int8 $a $k | .int16 => tryAs Int16 $a $k
    | .int32 => tryAs Int32 $a $k | .int64 => tryAs Int64 $a $k | .uint8 => tryAs UInt8 $a $k
    | .uint16 => tryAs UInt16 $a $k | .uint32 => tryAs UInt32 $a $k | .uint64 => tryAs UInt64 $a $k
    | _ => none
  r.getD (reject s!"bincount of an array of data type {($a : AnyNDArray).dtype.name}") : IO UInt32))

/-- Runs `k` on an array of a real data type, as `float64` weights. A macro, as `withIntegral`, so
that `k` is compiled for each data type: as a function, `withWeights` compiled it once, with its
entries read through the instances, and `bincount` with weights took 50 ns per entry. -/
macro "withWeights " a:term:max k:term : term => `((
  let r : Option (IO UInt32) := match ($a : AnyNDArray).dtype with
    | .bool => tryAs Bool $a $k | .int8 => tryAs Int8 $a $k | .int16 => tryAs Int16 $a $k
    | .int32 => tryAs Int32 $a $k | .int64 => tryAs Int64 $a $k | .uint8 => tryAs UInt8 $a $k
    | .uint16 => tryAs UInt16 $a $k | .uint32 => tryAs UInt32 $a $k | .uint64 => tryAs UInt64 $a $k
    | .float32 => tryAs Float32 $a $k | .float64 => tryAs Float $a $k
    | _ => none
  r.getD (reject s!"weights of data type {($a : AnyNDArray).dtype.name}") : IO UInt32))

/-- Parses the range of `histogram`. -/
def parseRange (s : String) : Option (Option (Float × Float)) :=
  if s == "none" then some none
  else match s.splitOn "," with
    | [a, b] => do
      let fa ← if a.startsWith "f:" then (a.drop 2).toString.toNat? else none
      let fb ← if b.startsWith "f:" then (b.drop 2).toString.toNat? else none
      return some (Float.ofBits fa.toUInt64, Float.ofBits fb.toUInt64)
    | _ => none

/-- Writes the two results of `histogram`. -/
def writeHist {β : Type} [Storage β] [HasDType β] (out : Out) (r : NDArray β × NDArray Float) :
    IO UInt32 := do
  (out.part 0).save r.1
  (out.part 1).save r.2
  return 0

/-- `digitize` on two arrays of the data type `α` (`none` for another data type). A top-level
function, which the compiler specializes for each data type: a local function taking the instances
would be compiled once, generically (a `digitize` 15 times slower). -/
def digitizeAs (α : Type) [Storage α] [HasDType α] [SortOrder α] [AsType α Float] (out : Out)
    (a b : AnyNDArray) (right : String) : Option (IO UInt32) := do
  let x ← HasDType.ofAny? (α := α) a
  let bins ← HasDType.ofAny? (α := α) b
  return do
    let some right := parseBool right | reject s!"bad flag {right}"
    match x.digitize? bins right with
    | some r => write out (toInt64 r)
    | none => reject "bins must be 1-dimensional and monotonic"

/-- The outer edges of `histogram` on an array of `float64` or integers. -/
def histOuter (a : AnyNDArray) (range : Option (Float × Float)) :
    Option (List Float × (Float × Float × Float)) :=
  match a with
  | ⟨.float64, x⟩ => (NDArray.histOuterFloat x range).map (x.toList, ·)
  | ⟨.int8, x⟩ => go x
  | ⟨.int16, x⟩ => go x
  | ⟨.int32, x⟩ => go x
  | ⟨.int64, x⟩ => go x
  | ⟨.uint8, x⟩ => go x
  | ⟨.uint16, x⟩ => go x
  | ⟨.uint32, x⟩ => go x
  | ⟨.uint64, x⟩ => go x
  | _ => none
where
  go {α : Type} [Storage α] [AsType α Int64] [AsType α Float] (x : NDArray α) :
      Option (List Float × (Float × Float × Float)) :=
    -- Exact for every integer type but `uint64`, which `histogram` rejects.
    let ints := x.toList.map fun v => (AsType.cast v : Int64).toInt
    (NDArray.histOuterInt ints range).map (x.toList.map AsType.cast, ·)

/-- `histogram` without weights of an array of `float64` or integers, from its buffer
(`histogram?`, `histogramInt?`); `none` for another data type. -/
def histNoWeights (a : AnyNDArray) (n : Nat) (range : Option (Float × Float)) :
    Option (Option (NDArray Nat × NDArray Float)) :=
  match a with
  | ⟨.float64, x⟩ => some (NDArray.histogram? x n range)
  | ⟨.int8, x⟩ => some (go x)
  | ⟨.int16, x⟩ => some (go x)
  | ⟨.int32, x⟩ => some (go x)
  | ⟨.int64, x⟩ => some (go x)
  | ⟨.uint8, x⟩ => some (go x)
  | ⟨.uint16, x⟩ => some (go x)
  | ⟨.uint32, x⟩ => some (go x)
  | ⟨.uint64, x⟩ => some (go x)
  | _ => none
where
  go {α : Type} [Storage α] [AsType α Int64] [AsType α Float] (x : NDArray α) :
      Option (NDArray Nat × NDArray Float) :=
    -- Exact for every integer type but `uint64`, which `histogram` rejects.
    NDArray.histogramInt? x (fun v => (AsType.cast v : Int64).toInt) n range

/-- The operations of `Numeric.NDArray.Histogram`. -/
def ops : List Op := [
  ⟨"histogram", 0, fun out _ args => do
    let (paths, rest) := (args.take (args.length - 2), args.drop (args.length - 2))
    let ins ← paths.mapM fun (p : String) => loadArray p
    match ins, rest with
    | a :: ws, [bins, range] => do
      let some n := bins.toNat? | reject s!"bad number of bins {bins}"
      let some range := parseRange range | reject s!"bad range {range}"
      if a.dtype == .uint64 then reject "uint64 entries are not supported" else
      if n = 0 then reject "bins must be positive" else
      match ws with
      | [] => match histNoWeights a n range with
        | some (some r) => writeHist out (toInt64 r.1, r.2)
        | some none => reject "invalid entries or range, or too many bins for the range"
        | none => reject "invalid entries or range"
      | [w] =>
        match HasDType.ofAny? (α := Float) w with
        | some wv =>
          if wv.shape != a.shape then reject "weights of another shape" else
          match a with
          | ⟨.float64, x⟩ =>
            -- From the buffers (`histogramWeighted?`).
            match NDArray.histogramWeighted? x wv n range with
            | some r => writeHist out r
            | none => reject "invalid entries or range, or too many bins for the range"
          | _ =>
            let some (xs, outer) := histOuter a range | reject "invalid entries or range"
            match NDArray.histogramWeightedOf xs wv.toList outer n with
            | some r => writeHist out r
            | none => reject "too many bins for the range"
        | none => reject "weights must be float64"
      | _ => reject "too many inputs"
    | _, _ => reject "expected the inputs, bins and range"⟩,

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
      if x.ndim = 1 ∧ x.size = 0 then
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
      let r := match a.dtype with
        | .bool => digitizeAs Bool out a b right | .int8 => digitizeAs Int8 out a b right
        | .int16 => digitizeAs Int16 out a b right | .int32 => digitizeAs Int32 out a b right
        | .int64 => digitizeAs Int64 out a b right | .uint8 => digitizeAs UInt8 out a b right
        | .uint16 => digitizeAs UInt16 out a b right | .uint32 => digitizeAs UInt32 out a b right
        | .uint64 => digitizeAs UInt64 out a b right
        | .float32 => digitizeAs Float32 out a b right
        | .float64 => digitizeAs Float out a b right | _ => none
      r.getD (reject "expected two arrays of the same real data type")
    | _, _ => reject "expected two inputs and right"⟩]

end NumericCli.Histogram
