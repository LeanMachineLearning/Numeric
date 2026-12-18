import NumericCli.Common

/-!
# `numeric-cli`: data types

Casting, promotion, arithmetic with promotion, `finfo` and `iinfo`, and the functions of complex
numbers.

* `astype OUT IN DTYPE` casts to the data type named `DTYPE`.
* `result_type OUT DTYPE1 DTYPE2` and `can_cast OUT DTYPE1 DTYPE2` take data type names and write a
  0-dimensional array: for `result_type`, the zero of the promoted type, so that the data type of the
  file is the answer; for `can_cast`, a boolean.
* `add_promote`, `sub_promote`, `mul_promote` and `div_promote` combine two arrays of any data types,
  as `np.add`, `np.subtract`, `np.multiply` and `np.divide`; `<name>_promote` does the same for the
  other binary functions (`floor_divide_promote`, `power_promote`, `equal_promote`, …).
* `isdtype OUT DTYPE KINDS` writes NumPy's `isdtype(DTYPE, KINDS)` as a 0-dimensional boolean
  array, with the kinds separated by `;` (`numeric`, `real floating;int8`, …).
* `constants OUT` writes `[e, inf, nan, pi]` as a float64 array.
* `finfo OUT DTYPE` writes `[bits, eps, max, min, smallest_normal]` and `iinfo OUT DTYPE` writes
  `[bits, min, max]`, as 1-dimensional arrays of the data type of the `finfo` or `iinfo` object.
* `real`, `imag`, `conj` and `complex_abs` act on complex arrays.
-/

open Numeric

namespace NumericCli.DTypeOps

/-- Parses a data type name, such as `int8` or `complex128`. -/
def parseDType (s : String) : Option DType := DType.ofName? s

/-- The 0-dimensional array of data type `dt` whose entry has all its bits zero. -/
def zeroScalar (dt : DType) : AnyNDArray := ⟨dt, NDArray.scalar (dt.ofBits fun _ => 0)⟩

/-- Writes an array of any data type. -/
def writeAny (out : Out) (a : AnyNDArray) : IO UInt32 := do
  out.saveAny a
  return 0

/-- A binary operation with promotion. -/
def promoting (name : String) (f : AnyNDArray → AnyNDArray → Except String AnyNDArray) : Op :=
  ⟨name, 2, fun out ins args => match ins, args with
    | [a, b], [] => match f a b with
      | .ok c => writeAny out c
      | .error e => reject e
    | _, _ => reject "expected two inputs and no argument"⟩

/-- An operation on complex arrays. -/
macro "cli_complexOp " name:term:max f:term : term =>
  `((
  ⟨$name, 1, fun out ins args => match ins, args with
    | [a], [] => match a.dtype with
      | .complex64 => match HasDType.ofAny? (α := Complex64) a with
        | some x => ($f : {α : Type} → [Storage α] → [HasDType α] → [HasDType (Complex α)] → [ComplexPart α] → [Add α] → [Mul α] → [Div α] → [Neg α] → [LT α] → [DecidableLT α] → [BEq α] → [Zero α] → [One α] → Out → NDArray (Complex α) → IO UInt32) out x
        | none => reject "unreachable"
      | .complex128 => match HasDType.ofAny? (α := Complex128) a with
        | some x => ($f : {α : Type} → [Storage α] → [HasDType α] → [HasDType (Complex α)] → [ComplexPart α] → [Add α] → [Mul α] → [Div α] → [Neg α] → [LT α] → [DecidableLT α] → [BEq α] → [Zero α] → [One α] → Out → NDArray (Complex α) → IO UInt32) out x
        | none => reject "unreachable"
      | dt => reject s!"{$name} expects a complex array, not {dt}"
    | _, _ => reject "expected one input and no argument"⟩ : Op))

/-- The operations on data types. -/
def ops : List Op := [
  ⟨"astype", 1, fun out ins args => match ins, args with
    | [a], [dt] => do
      let some dt := parseDType dt | reject s!"unknown data type {dt}"
      match a.astype? dt with
      | .ok b => writeAny out b
      | .error e => reject e
    | _, _ => reject "expected one input and a data type"⟩,
  ⟨"result_type", 0, fun out ins args => match ins, args with
    | [], [a, b] => do
      let some a := parseDType a | reject s!"unknown data type {a}"
      let some b := parseDType b | reject s!"unknown data type {b}"
      writeAny out (zeroScalar (DType.resultType a b))
    | _, _ => reject "expected two data types"⟩,
  ⟨"can_cast", 0, fun out ins args => match ins, args with
    | [], [a, b] => do
      let some a := parseDType a | reject s!"unknown data type {a}"
      let some b := parseDType b | reject s!"unknown data type {b}"
      write out (NDArray.scalar (DType.canCast a b))
    | _, _ => reject "expected two data types"⟩,
  promoting "add_promote" AnyNDArray.add?,
  promoting "sub_promote" AnyNDArray.sub?,
  promoting "mul_promote" AnyNDArray.mul?,
  promoting "div_promote" AnyNDArray.div?,
  promoting "floor_divide_promote" AnyNDArray.floorDivide?,
  promoting "remainder_promote" AnyNDArray.remainder?,
  promoting "power_promote" AnyNDArray.pow?,
  promoting "maximum_promote" AnyNDArray.maximum?,
  promoting "minimum_promote" AnyNDArray.minimum?,
  promoting "arctan2_promote" AnyNDArray.atan2?,
  promoting "hypot_promote" AnyNDArray.hypot?,
  promoting "copysign_promote" AnyNDArray.copysign?,
  promoting "nextafter_promote" AnyNDArray.nextafter?,
  promoting "logaddexp_promote" AnyNDArray.logaddexp?,
  promoting "equal_promote" AnyNDArray.equal?,
  promoting "not_equal_promote" AnyNDArray.notEqual?,
  promoting "less_promote" AnyNDArray.less?,
  promoting "less_equal_promote" AnyNDArray.lessEqual?,
  promoting "greater_promote" AnyNDArray.greater?,
  promoting "greater_equal_promote" AnyNDArray.greaterEqual?,
  promoting "bitwise_and_promote" AnyNDArray.bitwiseAnd?,
  promoting "bitwise_or_promote" AnyNDArray.bitwiseOr?,
  promoting "bitwise_xor_promote" AnyNDArray.bitwiseXor?,
  promoting "left_shift_promote" AnyNDArray.bitwiseLeftShift?,
  promoting "right_shift_promote" AnyNDArray.bitwiseRightShift?,
  promoting "logical_and_promote" AnyNDArray.logicalAnd?,
  promoting "logical_or_promote" AnyNDArray.logicalOr?,
  promoting "logical_xor_promote" AnyNDArray.logicalXor?,
  ⟨"isdtype", 0, fun out ins args => match ins, args with
    | [], [dt, kinds] => do
      let some dt := parseDType dt | reject s!"unknown data type {dt}"
      let parsed := (kinds.splitOn ";").map DType.KindArg.ofName?
      if parsed.any (·.isNone) then reject s!"unknown kind in {kinds}" else
      write out (NDArray.scalar (dt.isdtype (parsed.filterMap id)))
    | _, _ => reject "expected a data type and kinds separated by ';'"⟩,
  ⟨"constants", 0, fun out ins args => match ins, args with
    | [], [] => write out (NDArray.ofList1 [Constants.e, Constants.inf, Constants.nan, Constants.pi])
    | _, _ => reject "expected no argument"⟩,
  ⟨"finfo", 0, fun out ins args => match ins, args with
    | [], [dt] => do
      let some dt := parseDType dt | reject s!"unknown data type {dt}"
      let some fi := dt.finfo? | reject s!"{dt} is not a floating-point type"
      let vals := [fi.bits.toFloat, fi.eps, fi.max, fi.min, fi.smallestNormal]
      writeAny out ⟨fi.dtype, NDArray.ofList1 (vals.map CastTarget.ofFloat)⟩
    | _, _ => reject "expected a data type"⟩,
  ⟨"iinfo", 0, fun out ins args => match ins, args with
    | [], [dt] => do
      let some dt := parseDType dt | reject s!"unknown data type {dt}"
      let some ii := dt.iinfo? | reject s!"{dt} is not an integer type"
      let vals : List Int := [ii.bits, ii.min, ii.max]
      writeAny out ⟨ii.dtype, NDArray.ofList1 (vals.map fun v => ii.dtype.ofBits fun _ => UInt64.ofInt v)⟩
    | _, _ => reject "expected a data type"⟩,
  cli_complexOp "real" fun out x => write out (x.map (·.re)),
  cli_complexOp "imag" fun out x => write out (x.map (·.im)),
  cli_complexOp "conj" fun out x => write out (x.map Complex.conj),
  cli_complexOp "complex_abs" fun out x => write out (x.map Complex.abs)
]

end NumericCli.DTypeOps
