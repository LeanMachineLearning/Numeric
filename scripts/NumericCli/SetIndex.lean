import NumericCli.AdvancedIndex

/-!
# `numeric-cli`: assignment and advanced indexing

NumPy's `A[IDX] = V`, as functions returning the updated array:

* `numeric-cli set_index OUT A V IDX` and `numeric-cli fill_index OUT A X IDX`: a basic index `IDX`,
  written as in Python without brackets (`1, ::-1, ..., None`), and a value array `V` or a
  0-dimensional array `X` holding a scalar.

* `numeric-cli set_mask OUT A V MASK` and `numeric-cli fill_mask OUT A X MASK`: `A[MASK] = V` for a
  boolean array `MASK`.
* `numeric-cli set_index_array OUT A V IND AXIS` and `numeric-cli fill_index_array OUT A X IND AXIS`:
  `A[:, …, :, IND] = V` with `AXIS` full slices before the `int64` array `IND`.

* `numeric-cli multi_index_N OUT A ARR_0 … ARR_{N-1} IDX` (`N` from 1 to 4): NumPy's `A[IDX]` where
  the items of `IDX` are basic items or `@k`, the array `ARR_k` (an `int64` array of indices or a
  boolean mask).

`V` and `X` must have the data type of `A`: NumPy would cast them, `numeric-cli` rejects them.
-/

open Numeric

namespace NumericCli.SetIndex

/-- Runs `k` on two inputs of the same data type, any but the complex ones. -/
macro "withSame " a:term:max b:term:max k:term : term => `((
  withAll [$a, $b] fun xs => match xs with
    | [x, y] => ($k : {α : Type} → [Storage α] → [HasDType α] → NDArray α → NDArray α → IO UInt32) x y
    | _ => reject "expected two arrays" : IO UInt32))

/-- The scalar held by a 0-dimensional array. -/
@[specialize] def scalarOf {α : Type} [Storage α] (x : NDArray α) : Option α :=
  if h : x.shape = [] then some (x.item h) else none

/-- An operation on an array `A` and a value `V` of the same data type, with more arguments. -/
macro "cli_withValue " name:term:max f:term : term =>
  `((
  ⟨$name, 2, fun out ins args => match ins with
    | [a, v] => withSame a v fun x y => ($f : {α : Type} → [Storage α] → [HasDType α] → Out → NDArray α → NDArray α → List String → IO UInt32) out x y args
    | _ => reject "expected two inputs"⟩ : Op))

/-- An operation on an array `A`, a value `V` of the same data type and an index array of type `β`,
with more arguments. -/
macro "cli_withValueIndex " beta:term:max name:term:max f:term : term =>
  `((
  ⟨$name, 3, fun out ins args => match ins with
    | [a, v, b] => match HasDType.ofAny? (α := $beta) b with
      | some ind => withSame a v fun x y => ($f : {α : Type} → [Storage α] → [HasDType α] → Out → NDArray α → NDArray α → NDArray $beta → List String → IO UInt32) out x y ind args
      | none => reject s!"the third input must have data type {HasDType.dtype $beta}"
    | _ => reject "expected three inputs"⟩ : Op))

/-- The result of an assignment. -/
@[specialize] def finishSet {α : Type} [Storage α] [HasDType α] (out : Out) :
    Except String (NDArray α) → IO UInt32
  | .ok c => write out c
  | .error e => reject e

/-- The index arrays of `multi_index_N`: `int64` arrays of indices and boolean masks. -/
def advArray (b : AnyNDArray) : Option AdvItem :=
  match HasDType.ofAny? (α := Int64) b with
  | some ind => some (.array (ind.map Int64.toInt))
  | none => (HasDType.ofAny? (α := Bool) b).map .mask

/-- Parses the index of `multi_index_N`: basic items, and `@k` for the `k`-th array. -/
def parseAdvIndex (s : String) (arrs : List AnyNDArray) : Option (List AdvItem) :=
  if s.isEmpty then some [] else
  (s.splitOn ",").mapM fun t =>
    let t := t.trimAscii.toString
    if t.startsWith "@" then do
      let k ← (t.drop 1).toString.toNat?
      advArray (← arrs[k]?)
    else do
      match ← parseIndex t with
      | [it] => some (.basic it)
      | _ => none

/-- `multi_index_N`: indexing with `N` arrays. -/
def multiIndex (n : Nat) : Op :=
  ⟨s!"multi_index_{n}", n + 1, fun out ins args => match ins, args with
    | a :: arrs, [expr] =>
      match parseAdvIndex expr arrs with
      | none => reject s!"bad index {expr}"
      | some items => withArray a fun x => match x.indexArrays? items with
        | .ok c => write out c
        | .error e => reject e
    | _, _ => reject "bad arguments"⟩

/-- The operations of `numeric-cli` for assignment and advanced indexing. -/
def ops : List Op := [
  multiIndex 1, multiIndex 2, multiIndex 3, multiIndex 4,
  cli_withValueIndex Bool "set_mask" fun out x v mask args => match args with
    | [] => finishSet out (x.setMask? mask v)
    | _ => reject "bad arguments",
  cli_withValueIndex Bool "fill_mask" fun out x v mask args => match args with
    | [] => do
      let some s := scalarOf v | reject "the value must be 0-dimensional"
      finishSet out (x.fillMask? mask s)
    | _ => reject "bad arguments",
  cli_withValueIndex Int64 "set_index_array" fun out x v ind args => match args with
    | [axis] => do
      let some axis := axis.toNat? | reject s!"bad axis {axis}"
      finishSet out (x.setIndexArray? (ind.map Int64.toInt) axis v)
    | _ => reject "bad arguments",
  cli_withValueIndex Int64 "fill_index_array" fun out x v ind args => match args with
    | [axis] => do
      let some axis := axis.toNat? | reject s!"bad axis {axis}"
      let some s := scalarOf v | reject "the value must be 0-dimensional"
      finishSet out (x.fillIndexArray? (ind.map Int64.toInt) axis s)
    | _ => reject "bad arguments",
  cli_withValue "set_index" fun out x v args => match args with
    | [expr] => do
      let some items := parseIndex expr | reject s!"bad index {expr}"
      match x.setIndex? items v with
      | .ok c => write out c
      | .error e => reject e
    | _ => reject "bad arguments",
  cli_withValue "fill_index" fun out x v args => match args with
    | [expr] => do
      let some items := parseIndex expr | reject s!"bad index {expr}"
      let some s := scalarOf v | reject "the value must be 0-dimensional"
      match x.fillIndex? items s with
      | .ok c => write out c
      | .error e => reject e
    | _ => reject "bad arguments"
]

end NumericCli.SetIndex
