import Numeric

/-!
# `numeric-cli`

Runs one Numeric operation on arrays read from `.npy` files and writes the result to a `.npy` file.
The differential tests in `python/` run the same operation in NumPy and compare.

```
numeric-cli OP OUT IN... ARG...
```

An operation that NumPy would reject (incompatible shapes, out-of-range index, …) prints
`error: …` on the standard error and exits with code 2.
-/

open Numeric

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

/-- The error of an operation that NumPy would reject. -/
def reject (msg : String) : IO UInt32 := do
  IO.eprintln s!"error: {msg}"
  return 2

/-- Writes a result. -/
def write {α : Type} [Storage α] [HasDType α] (out : String) (a : NDArray α) : IO UInt32 := do
  a.save out
  return 0

/-- Operations on arrays of numbers. -/
def numericOp {α : Type} [Storage α] [HasDType α] [Add α] [Sub α] [Mul α] [Neg α] [Zero α] [One α]
    (op out : String) (a : NDArray α) (b? : Option (NDArray α)) (args : List String) :
    IO UInt32 := do
  let binary (f : α → α → α) : IO UInt32 := do
    let some b := b? | reject "missing second argument"
    match NDArray.zipWith? f a b with
    | some c => write out c
    | none => reject s!"shapes {a.shape} and {b.shape} do not broadcast"
  match op, args with
  | "roundtrip", [] => write out a
  | "add", [] => binary (· + ·)
  | "sub", [] => binary (· - ·)
  | "mul", [] => binary (· * ·)
  | "neg", [] => write out (-a)
  | "sum", [axes, keepdims] | "prod", [axes, keepdims] =>
    let some axes := parseAxes axes | reject s!"bad axes {axes}"
    match h : axisMask a.ndim axes with
    | none => reject s!"invalid axes {axes}"
    | some m =>
      let k := keepdims == "true"
      if op == "sum" then write out (a.reduce (·.foldl (· + ·) 0) m (length_axisMask h) k)
      else write out (a.reduce (·.foldl (· * ·) 1) m (length_axisMask h) k)
  | "matmul", [] =>
    let some b := b? | reject "missing second argument"
    match a.matmul? b with
    | some c => write out c
    | none => reject s!"shapes {a.shape} and {b.shape} do not fit"
  | "reshape", [dims] =>
    let some dims := parseInts dims | reject s!"bad shape {dims}"
    match a.reshape? dims with
    | some c => write out c
    | none => reject s!"cannot reshape {a.shape} to {dims}"
  | "permute", [axes] =>
    let some axes := parseInts axes | reject s!"bad axes {axes}"
    let some axes := axes.mapM (normalizeAxis a.ndim) | reject s!"bad axes {axes}"
    match a.permuteDims? axes with
    | some c => write out c
    | none => reject s!"{axes} is not a permutation of the axes of {a.shape}"
  | "transpose", [] => write out a.transpose
  | "broadcast_to", [dims] =>
    let some dims := parseInts dims | reject s!"bad shape {dims}"
    if dims.any (· < 0) then reject s!"bad shape {dims}" else
    match a.broadcastTo? (dims.map Int.toNat) with
    | some c => write out c
    | none => reject s!"cannot broadcast {a.shape} to {dims}"
  | "expand_dims", [axis] =>
    let some axis := axis.toInt? | reject s!"bad axis {axis}"
    let axis := if axis < 0 then axis + a.ndim + 1 else axis
    if h : 0 ≤ axis ∧ axis.toNat ≤ a.ndim then write out (a.expandDims axis.toNat h.2)
    else reject s!"axis {axis} out of range"
  | "index", [expr] =>
    let some items := parseIndex expr | reject s!"bad index {expr}"
    match a.index? items with
    | .ok c => write out c
    | .error e => reject e
  | op, args => reject s!"unknown operation {op} with arguments {args}"

def main (args : List String) : IO UInt32 := do
  match args with
  | op :: out :: rest =>
    let binaryOps := ["add", "sub", "mul", "matmul"]
    let (inputs, extra) := if binaryOps.contains op then (rest.take 2, rest.drop 2) else (rest.take 1, rest.drop 1)
    let arrays ← inputs.mapM fun (p : String) => AnyNDArray.load p
    match arrays with
    | [a] | [a, _] =>
      let b? := arrays[1]?
      match a.dtype with
      | .float64 =>
        let some x := HasDType.ofAny? (α := Float) a | reject "unreachable"
        let y? := b?.bind (HasDType.ofAny? (α := Float))
        numericOp op out x y? extra
      | .int64 =>
        let some x := HasDType.ofAny? (α := Int64) a | reject "unreachable"
        let y? := b?.bind (HasDType.ofAny? (α := Int64))
        numericOp op out x y? extra
      | dt =>
        if op == "roundtrip" then a.save out; return 0
        else reject s!"operation {op} is not supported on {dt} in numeric-cli"
    | _ => reject "missing input"
  | _ =>
    IO.eprintln "usage: numeric-cli OP OUT IN... ARG..."
    return 1
