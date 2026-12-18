import NumericCli.Common

/-!
# `numeric-cli`: joining and rearranging arrays

`concat`, `stack`, `unstack`, `tile`, `repeat`, `squeeze`, `flip`, `roll` and `moveaxis`, and the
helpers shared by the operations of milestone M6 (`Join`, `Sort`, `Search`, `Set`, `Take`).

Conventions for several arrays:

* An operation on a list of arrays (`concat`, `stack`) takes them as its arguments, before its other
  arguments: `numeric-cli concat OUT IN1 … INn AXIS`.
* An operation with several results (`unstack`, `nonzero`, `unique_*`) writes them to
  `OUT_0.npy`, `OUT_1.npy`, …, in order, and nothing else (`python/harness_multi.py` reads them).
-/

open Numeric

namespace NumericCli

/-- Runs `k` on the array if it has the data type of `α`. -/
@[specialize] def tryAs (α : Type) [Storage α] [HasDType α] (a : AnyNDArray) (k : NDArray α → IO UInt32) :
    Option (IO UInt32) :=
  (HasDType.ofAny? (α := α) a).map k

/-- Runs `k` on the arrays if they all have the data type of `α`. -/
@[specialize] def tryAllAs (α : Type) [Storage α] [HasDType α] (as : List AnyNDArray)
    (k : List (NDArray α) → IO UInt32) : Option (IO UInt32) :=
  (as.mapM (HasDType.ofAny? (α := α))).map k

/-- Runs `k` on the input, of any data type but the complex ones. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withArray " a:term:max k:term : term => `((
  (tryAs Bool $a $k <|>
    tryAs Int8 $a $k <|>
    tryAs Int16 $a $k <|>
    tryAs Int32 $a $k <|>
    tryAs Int64 $a $k <|>
    tryAs UInt8 $a $k <|>
    tryAs UInt16 $a $k <|>
    tryAs UInt32 $a $k <|>
    tryAs UInt64 $a $k <|>
    tryAs Float32 $a $k <|>
    tryAs Float $a $k).getD
    (reject s!"data type {($a : AnyNDArray).dtype} is not supported by this operation in numeric-cli") : IO UInt32))

/-- Runs `k` on a list of inputs of the same data type, any but the complex ones. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withAll " as:term:max k:term : term => `((
  (tryAllAs Bool $as $k <|>
    tryAllAs Int8 $as $k <|>
    tryAllAs Int16 $as $k <|>
    tryAllAs Int32 $as $k <|>
    tryAllAs Int64 $as $k <|>
    tryAllAs UInt8 $as $k <|>
    tryAllAs UInt16 $as $k <|>
    tryAllAs UInt32 $as $k <|>
    tryAllAs UInt64 $as $k <|>
    tryAllAs Float32 $as $k <|>
    tryAllAs Float $as $k).getD
    (reject "numeric-cli needs arrays of the same supported data type") : IO UInt32))

/-- Writes the `k`-th result of an operation with several results, to `OUT_k.npy`. -/
@[specialize] def writeAt {α : Type} [Storage α] [HasDType α] (out : Out) (k : Nat) (a : NDArray α) : IO Unit :=
  (out.part k).save a

/-- Writes the results of an operation with several results, to `OUT_0.npy`, `OUT_1.npy`, … -/
@[specialize] def writeList {α : Type} [Storage α] [HasDType α] (out : Out) (as : List (NDArray α)) :
    IO UInt32 := do
  for (a, k) in as.zipIdx do
    writeAt out k a
  return 0

/-- An array of indices, as NumPy's `int64` (`intp`). -/
def toInt64 (a : NDArray Nat) : NDArray Int64 := a.map fun k => Int64.ofNat k

/-- Parses an axis: `none` or an integer. -/
def parseAxis (s : String) : Option (Option Int) :=
  if s == "none" then some none else s.toInt?.map some

/-- A unary operation on an array of any data type. -/
macro "cli_anyUnary " name:term:max f:term : term =>
  `((
  ⟨$name, 1, fun out ins args => match ins with
    | [a] => withArray a fun x => ($f : {α : Type} → [Storage α] → [HasDType α] → Out → NDArray α → List String → IO UInt32) out x args
    | _ => reject "expected one input"⟩ : Op))

namespace Join

/-- An operation on a list of arrays, given before the other `nargs` arguments. -/
macro "cli_listOp " name:term:max nargs:term:max f:term : term =>
  `((
  ⟨$name, 0, fun out _ args => do
    let paths := args.take (args.length - $nargs)
    let ins ← paths.mapM fun (p : String) => AnyNDArray.load p
    withAll ins fun xs => ($f : {α : Type} → [Storage α] → [HasDType α] → Out → List (NDArray α) → List String → IO UInt32) out xs (args.drop (args.length - $nargs))⟩ : Op))

/-- The operations of `Numeric.NDArray.Join`. -/
def ops : List Op := [
  cli_listOp "concat" 1 fun out xs args => match args with
    | [axis] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      match NDArray.concat? xs axis with
      | some c => write out c
      | none => reject "cannot concatenate"
    | _ => reject "bad arguments",
  cli_listOp "stack" 1 fun out xs args => match args with
    | [axis] => do
      let some axis := axis.toInt? | reject s!"bad axis {axis}"
      match NDArray.stack? xs axis with
      | some c => write out c
      | none => reject "cannot stack"
    | _ => reject "bad arguments",
  cli_anyUnary "unstack" fun out x args => match args with
    | [axis] => do
      let some axis := axis.toInt? | reject s!"bad axis {axis}"
      match x.unstack? axis with
      | some cs => writeList out cs
      | none => reject s!"axis {axis} out of range"
    | _ => reject "bad arguments",
  cli_anyUnary "tile" fun out x args => match args with
    | [reps] => do
      let some reps := parseInts reps | reject s!"bad repetitions {reps}"
      match x.tile? reps with
      | some c => write out c
      | none => reject "negative repetitions"
    | _ => reject "bad arguments",
  cli_anyUnary "repeat" fun out x args => match args with
    | [reps, axis] => do
      let some reps := parseInts reps | reject s!"bad repetitions {reps}"
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      match x.repeat? reps axis with
      | some c => write out c
      | none => reject "invalid repetitions or axis"
    | _ => reject "bad arguments",
  cli_anyUnary "squeeze" fun out x args => match args with
    | [axes] => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      match x.squeeze? axes with
      | some c => write out c
      | none => reject "invalid axes"
    | _ => reject "bad arguments",
  cli_anyUnary "flip" fun out x args => match args with
    | [axes] => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      match x.flip? axes with
      | some c => write out c
      | none => reject "invalid axes"
    | _ => reject "bad arguments",
  cli_anyUnary "roll" fun out x args => match args with
    | [shift, axes] => do
      let some shift := parseInts shift | reject s!"bad shift {shift}"
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      match x.roll? shift axes with
      | some c => write out c
      | none => reject "invalid shift or axes"
    | _ => reject "bad arguments",
  cli_anyUnary "moveaxis" fun out x args => match args with
    | [src, dst] => do
      let some src := parseInts src | reject s!"bad source {src}"
      let some dst := parseInts dst | reject s!"bad destination {dst}"
      match x.moveaxes? src dst with
      | some c => write out c
      | none => reject "invalid axes"
    | _ => reject "bad arguments"
]

end Join

end NumericCli
