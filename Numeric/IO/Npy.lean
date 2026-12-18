/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.DType
public import Numeric.Properties.DType
public import Numeric.NDArray.Manipulation
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# `.npy` files

Reading and writing NumPy's `.npy` format (versions 1.0, 2.0 and 3.0 for reading, 1.0 for writing):
a magic string, a header that is a Python dictionary literal with the keys `descr`, `fortran_order`
and `shape`, and the entries in row-major order (or column-major order if `fortran_order` is true).
-/

@[expose] public section

namespace Numeric

namespace Npy

/-! ### Header -/

/-- The Python literal for a shape: `()`, `(3,)`, `(2, 3)`. -/
def shapeLiteral : Shape → String
  | [] => "()"
  | [n] => s!"({n},)"
  | s => "(" ++ ", ".intercalate (s.map toString) ++ ")"

/-- The header of a `.npy` file of version 1.0, padded so that the data starts at a multiple of
64 bytes. -/
def header (dt : DType) (s : Shape) : String :=
  let dict := s!"\{'descr': '{dt.descr}', 'fortran_order': False, 'shape': {shapeLiteral s}, }"
  -- magic (6) + version (2) + length (2) + dict + padding + newline
  let total := 10 + dict.length + 1
  let pad := (64 - total % 64) % 64
  dict ++ "".pushn ' ' pad ++ "\n"

/-- A value of the header dictionary. -/
inductive PyValue where
  | str (s : String)
  | bool (b : Bool)
  | tuple (xs : List Nat)
deriving Repr, Inhabited

/-- Skips spaces. -/
def skipSpaces : List Char → List Char
  | c :: cs => if c.isWhitespace then skipSpaces cs else c :: cs
  | [] => []

/-- Parses a natural number. -/
def parseNat (cs : List Char) : Option (Nat × List Char) :=
  let digits := cs.takeWhile Char.isDigit
  if digits.isEmpty then none
  else some (digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0, cs.drop digits.length)

/-- Parses the entries of a tuple of natural numbers, after the opening parenthesis. -/
def parseTupleEntries (cs : List Char) (acc : List Nat) (fuel : Nat) : Option (List Nat × List Char) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match skipSpaces cs with
    | ')' :: rest => some (acc.reverse, rest)
    | cs =>
      match parseNat cs with
      | none => none
      | some (n, rest) =>
        match skipSpaces rest with
        | ',' :: rest => parseTupleEntries rest (n :: acc) fuel
        | ')' :: rest => some ((n :: acc).reverse, rest)
        | _ => none

/-- Parses a value of the header dictionary. -/
def parseValue (cs : List Char) : Option (PyValue × List Char) :=
  match skipSpaces cs with
  | '\'' :: rest =>
    let s := rest.takeWhile (· ≠ '\'')
    some (.str (String.ofList s), rest.drop (s.length + 1))
  | 'T' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
  | 'F' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
  | '(' :: rest => (parseTupleEntries rest [] (rest.length + 1)).map fun (xs, rest) => (.tuple xs, rest)
  | _ => none

/-- Parses the entries of the header dictionary, after the opening brace. -/
def parseDictEntries (cs : List Char) (acc : List (String × PyValue)) (fuel : Nat) :
    Option (List (String × PyValue)) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match skipSpaces cs with
    | '}' :: _ => some acc
    | '\'' :: rest =>
      let key := rest.takeWhile (· ≠ '\'')
      let rest := skipSpaces (rest.drop (key.length + 1))
      match rest with
      | ':' :: rest =>
        match parseValue rest with
        | none => none
        | some (v, rest) =>
          let acc := (String.ofList key, v) :: acc
          match skipSpaces rest with
          | ',' :: rest => parseDictEntries rest acc fuel
          | '}' :: _ => some acc
          | _ => none
      | _ => none
    | _ => none

/-- Parses the header dictionary. -/
def parseHeader (h : String) : Except String (String × Bool × Shape) := do
  let cs := skipSpaces h.toList
  let entries ← match cs with
    | '{' :: rest =>
      match parseDictEntries rest [] (rest.length + 1) with
      | some e => pure e
      | none => throw s!"cannot parse the header {h}"
    | _ => throw s!"cannot parse the header {h}"
  let descr ← match entries.lookup "descr" with
    | some (.str d) => pure d
    | _ => throw "the header has no 'descr'"
  let fortran ← match entries.lookup "fortran_order" with
    | some (.bool b) => pure b
    | _ => throw "the header has no 'fortran_order'"
  let shape ← match entries.lookup "shape" with
    | some (.tuple s) => pure s
    | _ => throw "the header has no 'shape'"
  pure (descr, fortran, shape)

/-! ### Data -/

/-- Reads the `n` bytes at `offset` as a little-endian (or big-endian) unsigned integer. -/
def readUInt (bytes : ByteArray) (offset n : Nat) (bigEndian : Bool) : UInt64 :=
  (List.range n).foldl (fun acc k =>
    let pos := if bigEndian then offset + k else offset + n - 1 - k
    (acc <<< 8) ||| (bytes.get! pos).toUInt64) 0

/-- Appends the low `n` bytes of `x`, little-endian. -/
def pushUInt (bytes : ByteArray) (x : UInt64) (n : Nat) : ByteArray :=
  (List.range n).foldl (fun b k => b.push (x >>> (8 * k).toUInt64).toUInt8) bytes

/-- Encodes an array in the `.npy` format, version 1.0. -/
def encode (a : AnyNDArray) : ByteArray := Id.run do
  let h := header a.dtype a.shape
  let mut bytes := ByteArray.emptyWithCapacity (10 + h.length + a.shape.size * a.dtype.itemsize)
  bytes := bytes.push 0x93
  bytes := bytes ++ "NUMPY".toUTF8
  bytes := bytes.push 1
  bytes := bytes.push 0
  bytes := pushUInt bytes h.length.toUInt64 2
  bytes := bytes ++ h.toUTF8
  let dt := a.dtype
  for x in a.arr.toArray do
    for k in [0:dt.words] do
      bytes := pushUInt bytes (dt.toBits x k) dt.wordSize
  return bytes

/-- Decodes an array in the `.npy` format. -/
def decode (bytes : ByteArray) : Except String AnyNDArray := do
  let magic := [0x93, 0x4E, 0x55, 0x4D, 0x50, 0x59]
  unless bytes.size ≥ 10 && (List.range 6).all (fun k => bytes.get! k == magic[k]!) do
    throw "not a .npy file"
  let major := bytes.get! 6
  let (hlen, hstart) ←
    if major == 1 then pure ((readUInt bytes 8 2 false).toNat, 10)
    else if major == 2 || major == 3 then pure ((readUInt bytes 8 4 false).toNat, 12)
    else throw s!"unsupported .npy version {major}"
  unless bytes.size ≥ hstart + hlen do throw "truncated .npy header"
  let h ← match String.fromUTF8? (bytes.extract hstart (hstart + hlen)) with
    | some h => pure h
    | none => throw "the .npy header is not valid UTF-8"
  let (descr, fortran, shape) ← parseHeader h
  let (bigEndian, code) ← match descr.toList with
    | c :: code =>
      if c == '<' || c == '|' || c == '=' then pure (false, String.ofList code)
      else if c == '>' then pure (true, String.ofList code)
      else throw s!"unsupported data type {descr}"
    | [] => throw "empty data type"
  let dt ← match DType.ofTypecode? code with
    | some dt => pure dt
    | none => throw s!"unsupported data type {descr}"
  let dataStart := hstart + hlen
  let n := shape.size
  unless bytes.size ≥ dataStart + n * dt.itemsize do throw "truncated .npy data"
  -- In Fortran order, the entries are those of the transposed array in row-major order.
  let storedShape := if fortran then shape.reverse else shape
  let entries : Array dt.type := Array.ofFn fun (k : Fin n) =>
    dt.ofBits fun w => readUInt bytes (dataStart + k * dt.itemsize + w * dt.wordSize) dt.wordSize bigEndian
  let stored : NDArray dt.type ← match NDArray.ofArray? storedShape entries with
    | some a => pure a
    | none => throw "inconsistent .npy shape"
  if fortran then pure ⟨dt, stored.transpose⟩ else pure ⟨dt, stored⟩

end Npy

namespace AnyNDArray

/-- Writes the array to a `.npy` file. -/
def save (a : AnyNDArray) (path : System.FilePath) : IO Unit :=
  IO.FS.writeBinFile path (Npy.encode a)

/-- Reads an array from a `.npy` file. -/
def load (path : System.FilePath) : IO AnyNDArray := do
  match Npy.decode (← IO.FS.readBinFile path) with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{path}: {e}")

end AnyNDArray

namespace NDArray

/-- Writes the array to a `.npy` file. -/
def save {α : Type} [Storage α] [HasDType α] (a : NDArray α) (path : System.FilePath) : IO Unit :=
  (HasDType.toAny a).save path

/-- Reads an array of entries of type `α` from a `.npy` file. Fails if the file holds another data
type. -/
def load (α : Type) [Storage α] [HasDType α] (path : System.FilePath) : IO (NDArray α) := do
  let a ← AnyNDArray.load path
  match HasDType.ofAny? a with
  | some b => pure b
  | none => throw (IO.userError s!"{path}: expected {HasDType.dtype α}, found {a.dtype}")

end NDArray

end Numeric
