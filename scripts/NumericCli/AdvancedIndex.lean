import NumericCli.Join

/-!
# `numeric-cli`: advanced indexing

* `numeric-cli take OUT A IND AXIS` and `numeric-cli take_along_axis OUT A IND AXIS`, with `AXIS` an
  integer or `none`;
* `numeric-cli index_array OUT A IND K`: `A[:, …, :, IND]` with `K` full slices first;
* `numeric-cli mask_index OUT A MASK`: `A[MASK]`.

`A` may have any data type; `IND` must be an `int64` array and `MASK` a `bool` array.
-/

open Numeric

namespace NumericCli.AdvancedIndex

/-- An operation on an array of any data type and an array of type `β`. -/
def withIndexArray (β : Type) [Storage β] [HasDType β] (name : String)
    (f : {α : Type} → [Storage α] → [HasDType α] → String → NDArray α → NDArray β → List String →
      IO UInt32) : Op :=
  ⟨name, 2, fun out ins args => match ins with
    | [a, b] => match HasDType.ofAny? (α := β) b with
      | some ind => withAny a fun x => f out x ind args
      | none => reject s!"the second input must have data type {HasDType.dtype β}"
    | _ => reject "expected two inputs"⟩

/-- The `int64` indices as integers. -/
def toInt (ind : NDArray Int64) : NDArray Int := ind.map Int64.toInt

/-- The operations of `Numeric.NDArray.AdvancedIndex`. -/
def ops : List Op := [
  withIndexArray Int64 "take" fun out x ind args => match args with
    | [axis] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      match x.take? (toInt ind) axis with
      | some c => write out c
      | none => reject "invalid axis or index"
    | _ => reject "bad arguments",
  withIndexArray Int64 "take_along_axis" fun out x ind args => match args with
    | [axis] => do
      let some axis := parseAxis axis | reject s!"bad axis {axis}"
      match x.takeAlongAxis? (toInt ind) axis with
      | some c => write out c
      | none => reject "invalid axis, shapes or index"
    | _ => reject "bad arguments",
  withIndexArray Int64 "index_array" fun out x ind args => match args with
    | [k] => do
      let some k := k.toNat? | reject s!"bad number of slices {k}"
      match x.indexArray? (toInt ind) k with
      | some c => write out c
      | none => reject "too many indices or index out of range"
    | _ => reject "bad arguments",
  withIndexArray Bool "mask_index" fun out x mask args => match args with
    | [] => match x.maskIndex? mask with
      | some c => write out c
      | none => reject "the mask does not match the leading axes"
    | _ => reject "bad arguments"
]

end NumericCli.AdvancedIndex
