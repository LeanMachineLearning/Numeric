import Numeric

/-!
# `numeric-cli`: common definitions

An operation of `numeric-cli` reads its input arrays, takes string arguments, and writes its result
to a `.npy` file. Each area of the library registers its operations in a list of `Op`s, in its own
file of `scripts/NumericCli/`, and `scripts/NumericCli.lean` puts the lists together.
-/

open Numeric

namespace NumericCli

/-- Where an operation puts its results: in `.npy` files (`numeric-cli`), or in memory
(`numeric-bench`, which times the operation without writing files). -/
inductive Out where
  /-- The result goes to `path`; the `k`-th of several results goes to `path_k.npy`. -/
  | file (path : String)
  /-- The results are appended to the array that the reference holds. -/
  | keep (results : IO.Ref (Array AnyNDArray))

namespace Out

/-- The place of the `k`-th of several results. -/
def part : Out → Nat → Out
  | .file path, k => .file s!"{path}_{k}.npy"
  | o, _ => o

/-- Puts a result of any data type. -/
def saveAny : Out → AnyNDArray → IO Unit
  | .file path, a => a.save path
  | .keep results, a => results.modify (·.push a)

/-- Puts a result. -/
@[specialize] def save {α : Type} [Storage α] [HasDType α] (o : Out) (a : NDArray α) : IO Unit :=
  o.saveAny (HasDType.toAny a)

end Out

/-- The arrays read from files so far, while `numeric-bench` keeps them (`some`). An operation that
reads its own inputs (one taking a list of arrays, whose paths are among its arguments) then reads
them from memory when it is timed, as the other operations get theirs. -/
initialize loadedArrays : IO.Ref (Option (List (String × AnyNDArray))) ← IO.mkRef none

/-- Reads an array from a `.npy` file, or from memory if `numeric-bench` keeps the arrays read and has
read this one. -/
def loadArray (path : String) : IO AnyNDArray := do
  match ← loadedArrays.get with
  | none => AnyNDArray.load path
  | some kept =>
    match kept.lookup path with
    | some a => pure a
    | none =>
      let a ← AnyNDArray.load path
      loadedArrays.set (some ((path, a) :: kept))
      pure a

/-- An operation of `numeric-cli`. -/
structure Op where
  /-- The name of the operation on the command line. -/
  name : String
  /-- The number of input arrays. -/
  arity : Nat
  /-- Runs the operation: where its results go, input arrays, extra arguments. Returns `0` on
  success and `2` (through `reject`) when NumPy would reject the operation. -/
  run : Out → List AnyNDArray → List String → IO UInt32

/-- Parses a comma-separated list of integers. The empty string is the empty list. -/
def parseInts (s : String) : Option (List Int) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM fun t => t.trimAscii.toString.toInt?

/-- Parses an axis argument: `none`, or a comma-separated list of integers. -/
def parseAxes (s : String) : Option (Option (List Int)) :=
  if s == "none" then some none else (parseInts s).map some

/-- Parses a basic index written as in Python, without brackets: `1, ::-1, ..., None, 2:5`. -/
def parseIndex (s : String) : Option (List IndexItem) :=
  if s.isEmpty then some [] else
  (s.splitOn ",").mapM fun t =>
    let t := t.trimAscii.toString
    if t == "..." then some .ellipsis
    else if t == "None" then some .newaxis
    else if t.contains ':' then
      let parts := t.splitOn ":"
      let part (k : Nat) : Option (Option Int) :=
        match parts[k]? with
        | none => some none
        | some p => let p := p.trimAscii.toString; if p.isEmpty then some none else p.toInt?.map some
      if parts.length > 3 then none
      else do
        let start ← part 0
        let stop ← part 1
        let step ← part 2
        some (.slice { start, stop, step })
    else t.toInt?.map .int

/-- Rejects an operation, as NumPy would: prints the message and returns the exit code 2. -/
def reject (msg : String) : IO UInt32 := do
  IO.eprintln s!"error: {msg}"
  return 2

/-- Writes a result. -/
@[specialize] def write {α : Type} [Storage α] [HasDType α] (out : Out) (a : NDArray α) : IO UInt32 := do
  out.save a
  return 0


/-- The element types that `numeric-cli` handles in generic numeric operations. -/
class CliNum (α : Type) extends Storage α, HasDType α, Add α, Sub α, Mul α, Neg α, Zero α, One α, Conjugate α,
  PairwiseSumOps α

instance : CliNum Float := {}
instance : CliNum Int64 := {}

/-- Runs `k` on the input as a `float64` or `int64` array; rejects other data types. Its continuation is copied into each branch, so
that each copy compiles for its data type: a function taking the continuation would compile it once,
through instance arguments, unboxed in none of the branches. -/
macro "withNum " a:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype with
  | .float64 => match HasDType.ofAny? (α := Float) $a with
    | some x => ($k : NDArray Float → IO UInt32) x
    | none => reject "unreachable"
  | .int64 => match HasDType.ofAny? (α := Int64) $a with
    | some x => ($k : NDArray Int64 → IO UInt32) x
    | none => reject "unreachable"
  | dt => reject s!"data type {dt} is not supported by this operation in numeric-cli" : IO UInt32))

/-- Runs `k` on two inputs of the same data type, `float64` or `int64`, as `withNum`. -/
macro "withNum2 " a:term:max b:term:max k:term : term => `((
  match ($a : AnyNDArray).dtype, ($b : AnyNDArray).dtype with
  | .float64, .float64 =>
    match HasDType.ofAny? (α := Float) $a, HasDType.ofAny? (α := Float) $b with
    | some x, some y => ($k : NDArray Float → NDArray Float → IO UInt32) x y
    | _, _ => reject "unreachable"
  | .int64, .int64 =>
    match HasDType.ofAny? (α := Int64) $a, HasDType.ofAny? (α := Int64) $b with
    | some x, some y => ($k : NDArray Int64 → NDArray Int64 → IO UInt32) x y
    | _, _ => reject "unreachable"
  | da, db =>
    reject s!"data types {da} and {db} are not supported by this operation in numeric-cli" : IO UInt32))

/-- An input as an array of the type of `x`, if it has that type. -/
@[inline] def sameTypeAs? {α : Type} [Storage α] [HasDType α] (_ : NDArray α) (b : AnyNDArray) :
    Option (NDArray α) :=
  HasDType.ofAny? b

end NumericCli
