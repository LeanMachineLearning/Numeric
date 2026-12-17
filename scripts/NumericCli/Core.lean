import NumericCli.Common

/-!
# `numeric-cli`: operations of the core library

Arithmetic, reductions, `matmul`, manipulation and basic indexing.
-/

open Numeric

namespace NumericCli.Core

/-- A unary operation on `float64` or `int64` arrays. -/
def unary (name : String) (f : {α : Type} → [CliNum α] → NDArray α → List String → IO UInt32) : Op :=
  ⟨name, 1, fun out ins args => match ins with
    | [a] => withNum a fun x => f x (out :: args)
    | _ => reject "expected one input"⟩

/-- A binary broadcasting operation on `float64` or `int64` arrays. -/
def binary (name : String) (f : {α : Type} → [CliNum α] → α → α → α) : Op :=
  ⟨name, 2, fun out ins args => match ins, args with
    | [a, b], [] => withNum2 a b fun x y =>
      match NDArray.zipWith? f x y with
      | some c => write out c
      | none => reject s!"shapes {x.shape} and {y.shape} do not broadcast"
    | _, _ => reject "expected two inputs and no argument"⟩

/-- `vecdot` along `axis` of two arrays of the same element type, written to `out`. -/
def vecdotRun {α : Type} [Storage α] [HasDType α] [Add α] [Mul α] [Zero α] [Conjugate α]
    (out : String) (x y : NDArray α) (axis : Int) : IO UInt32 :=
  match x.vecdot? y axis with
  | some c => write out c
  | none => reject s!"shapes {x.shape} and {y.shape} do not fit along axis {axis}"

/-- The operations of the core library. -/
def ops : List Op := [
  ⟨"roundtrip", 1, fun out ins args => match ins, args with
    | [a], [] => do a.save out; return 0
    | _, _ => reject "expected one input"⟩,
  binary "add" (· + ·),
  binary "sub" (· - ·),
  binary "mul" (· * ·),
  unary "neg" fun x args => match args with
    | [out] => write out (-x)
    | _ => reject "bad arguments",
  unary "sum" fun x args => match args with
    | [out, axes, keepdims] => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      match h : axisMask x.ndim axes with
      | none => reject s!"invalid axes {axes}"
      | some m => write out (x.reduceFold (· + ·) 0 m (length_axisMask h) (keepdims == "true"))
    | _ => reject "bad arguments",
  unary "prod" fun x args => match args with
    | [out, axes, keepdims] => do
      let some axes := parseAxes axes | reject s!"bad axes {axes}"
      match h : axisMask x.ndim axes with
      | none => reject s!"invalid axes {axes}"
      | some m => write out (x.reduceFold (· * ·) 1 m (length_axisMask h) (keepdims == "true"))
    | _ => reject "bad arguments",
  ⟨"matmul", 2, fun out ins args => match ins, args with
    | [a, b], [] => withNum2 a b fun x y =>
      match x.matmul? y with
      | some c => write out c
      | none => reject s!"shapes {x.shape} and {y.shape} do not fit"
    | _, _ => reject "expected two inputs"⟩,
  ⟨"tensordot", 2, fun out ins args => match ins, args with
    | [a, b], [n] => withNum2 a b fun x y =>
      match n.toNat? with
      | none => reject s!"bad number of axes {n}"
      | some n =>
        match x.tensordot? y n with
        | some c => write out c
        | none => reject s!"shapes {x.shape} and {y.shape} do not fit for {n} axes"
    | _, _ => reject "expected two inputs and the number of axes"⟩,
  ⟨"vecdot", 2, fun out ins args => match ins, args with
    | [a, b], [axis] =>
      match axis.toInt? with
      | none => reject s!"bad axis {axis}"
      | some axis =>
        match a.dtype, b.dtype with
        | .complex128, .complex128 =>
          match HasDType.ofAny? (α := Complex128) a, HasDType.ofAny? (α := Complex128) b with
          | some x, some y => vecdotRun out x y axis
          | _, _ => reject "unreachable"
        | .complex64, .complex64 =>
          match HasDType.ofAny? (α := Complex64) a, HasDType.ofAny? (α := Complex64) b with
          | some x, some y => vecdotRun out x y axis
          | _, _ => reject "unreachable"
        | _, _ => withNum2 a b fun x y => vecdotRun out x y axis
    | _, _ => reject "expected two inputs and an axis"⟩,
  unary "reshape" fun x args => match args with
    | [out, dims] => do
      let some dims := parseInts dims | reject s!"bad shape {dims}"
      match x.reshape? dims with
      | some c => write out c
      | none => reject s!"cannot reshape {x.shape} to {dims}"
    | _ => reject "bad arguments",
  unary "permute" fun x args => match args with
    | [out, axes] => do
      let some axes := parseInts axes | reject s!"bad axes {axes}"
      let some axes := axes.mapM (normalizeAxis x.ndim) | reject s!"bad axes {axes}"
      match x.permuteDims? axes with
      | some c => write out c
      | none => reject s!"{axes} is not a permutation of the axes of {x.shape}"
    | _ => reject "bad arguments",
  unary "transpose" fun x args => match args with
    | [out] => write out x.transpose
    | _ => reject "bad arguments",
  unary "broadcast_to" fun x args => match args with
    | [out, dims] => do
      let some dims := parseInts dims | reject s!"bad shape {dims}"
      if dims.any (· < 0) then reject s!"bad shape {dims}" else
      match x.broadcastTo? (dims.map Int.toNat) with
      | some c => write out c
      | none => reject s!"cannot broadcast {x.shape} to {dims}"
    | _ => reject "bad arguments",
  unary "expand_dims" fun x args => match args with
    | [out, axis] => do
      let some axis := axis.toInt? | reject s!"bad axis {axis}"
      let axis := if axis < 0 then axis + x.ndim + 1 else axis
      if h : 0 ≤ axis ∧ axis.toNat ≤ x.ndim then write out (x.expandDims axis.toNat h.2)
      else reject s!"axis {axis} out of range"
    | _ => reject "bad arguments",
  unary "index" fun x args => match args with
    | [out, expr] => do
      let some items := parseIndex expr | reject s!"bad index {expr}"
      match x.index? items with
      | .ok c => write out c
      | .error e => reject e
    | _ => reject "bad arguments"
]

end NumericCli.Core
