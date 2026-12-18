/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic
public import Numeric.Properties.NDArray.Basic

/-!
# Printing arrays

Arrays print as in NumPy: `toString a` is NumPy's `str(a)` and `repr a` is NumPy's `repr(a)`.

* Floating-point numbers are printed with the fewest significant digits that read back to the same
  number (NumPy's default), in positional notation between `1e-4` and `1e16` and in scientific
  notation otherwise: `0.1`, `1.`, `1e+16`, `nan`, `-inf`.
* The entries of an array are aligned: integers on the right, floating-point numbers on their decimal
  point.
* Arrays with more than 1000 entries are summarized with `...`, keeping 3 entries at each end of each
  axis.

Line wrapping (NumPy's `linewidth`) is not implemented.
-/

@[expose] public section

universe u

namespace Numeric

/-- The first `n` characters of a string. -/
def strTake (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- A string without its first `n` characters. -/
def strDrop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-! ### Shortest decimal representation of floats -/

/-- The sign, the integer mantissa and the binary exponent of a finite float: `x = ±m * 2^e`. -/
def floatParts (x : Float) : Bool × Nat × Int :=
  let bits := x.toBits
  let sign := bits >>> 63 == 1
  let expBits := ((bits >>> 52) &&& 0x7FF).toNat
  let frac := (bits &&& 0xFFFFFFFFFFFFF).toNat
  if expBits == 0 then (sign, frac, -1074)
  else (sign, frac + 2 ^ 52, (expBits : Int) - 1075)

/-- The digits of a natural number. -/
def natDigits (n : Nat) : String := String.ofList (Nat.toDigits 10 n)

/-- The decimal exponent `k` of the positive rational `num / den`: `10^k ≤ num / den < 10^(k+1)`. -/
def decimalExponent (num den : Nat) : Int := Id.run do
  -- Start from the number of digits of the integer part, then adjust.
  let mut k : Int := (natDigits (num / den)).length - 1
  if num / den == 0 then
    k := -1
    -- Lower `k` until `10^k ≤ num / den`.
    let mut scaled := num * 10
    for _ in [0:400] do
      if scaled ≥ den then break
      scaled := scaled * 10
      k := k - 1
  return k

/-- `num / den` rounded to the nearest integer, ties to even. -/
def roundHalfEven (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r > den then q + 1
  else if 2 * r < den then q
  else if q % 2 == 0 then q else q + 1

/-- The `p` significant decimal digits of the positive number `num / den`, rounded to nearest, and the
decimal exponent of the first one. -/
def roundDigits (num den : Nat) (p : Nat) : Nat × Int :=
  let k := decimalExponent num den
  let shift : Int := (p : Int) - 1 - k
  let q :=
    if 0 ≤ shift then roundHalfEven (num * 10 ^ shift.toNat) den
    else roundHalfEven num (den * 10 ^ (-shift).toNat)
  if q ≥ 10 ^ p then (q / 10, k + 1) else (q, k)

/-- The float `q * 10^(k - (p - 1))`. -/
def floatOfDigits (q : Nat) (k : Int) (p : Nat) : Float :=
  let e : Int := k - ((p : Int) - 1)
  if 0 ≤ e then Float.ofScientific q false e.toNat else Float.ofScientific q true (-e).toNat

/-- The shortest digits `q` (with `p` digits) and decimal exponent `k` such that
`q * 10^(k - (p - 1))` reads back to `|x|`, for a finite nonzero float. -/
def shortestDigits (x : Float) : Nat × Int × Nat := Id.run do
  let (_, m, e) := floatParts x
  let (num, den) := if 0 ≤ e then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
  let ax := x.abs
  for p in [1:18] do
    let (q, k) := roundDigits num den p
    if (floatOfDigits q k p).toBits == ax.toBits then return (q, k, p)
  let (q, k) := roundDigits num den 17
  return (q, k, 17)

/-- The digits of `q`, padded with zeros on the left to `p` digits. -/
def padDigits (q p : Nat) : String :=
  let s := natDigits q
  "".pushn '0' (p - s.length) ++ s

/-- The shortest representation of a float that reads back to it, as NumPy prints the entries of
arrays: `0.1`, `1.`, `-2.5`, `1e+16`, `1.5e-05`, `nan`, `inf`. -/
def formatFloat (x : Float) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x < 0 then "-inf" else "inf")
  else if x == 0 then (if x.toBits >>> 63 == 1 then "-0." else "0.")
  else
    let sign := if x < 0 then "-" else ""
    let (q, k, p) := shortestDigits x
    let digits := padDigits q p
    if -4 ≤ k ∧ k < 16 then
      if 0 ≤ k then
        let intLen := k.toNat + 1
        let intPart := strTake digits intLen ++ "".pushn '0' (intLen - p)
        let fracPart := strDrop digits intLen
        sign ++ intPart ++ "." ++ fracPart
      else
        sign ++ "0." ++ "".pushn '0' ((-k).toNat - 1) ++ digits
    else
      let mant := if p = 1 then digits else strTake digits 1 ++ "." ++ strDrop digits 1
      let expAbs := natDigits k.natAbs
      let expStr := (if k < 0 then "-" else "+") ++ (if expAbs.length < 2 then "0" ++ expAbs else expAbs)
      sign ++ mant ++ "e" ++ expStr

/-- `x` in positional notation, with its shortest digits but at most `prec` fractional digits:
NumPy's array printing (`floatmode='maxprec'`). -/
def formatFloatPositional (x : Float) (prec : Nat := 8) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x < 0 then "-inf" else "inf")
  else if x == 0 then (if x.toBits >>> 63 == 1 then "-0." else "0.")
  else
    let sign := if x < 0 then "-" else ""
    let (q, k, p) := shortestDigits x
    -- Round to `prec` fractional digits when the shortest digits have more.
    let (q, k, p) :=
      if (p : Int) - 1 - k > prec then
        let (num, den) := let (_, m, e) := floatParts x
          if 0 ≤ e then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
        let p' : Int := k + 1 + prec
        if p' ≤ 0 then (0, (0 : Int), 1)
        else
          let (q', k') := roundDigits num den p'.toNat
          -- Remove the trailing zeros.
          let rec trim (q : Nat) (p : Nat) (fuel : Nat) : Nat × Nat :=
            match fuel with
            | 0 => (q, p)
            | fuel + 1 => if p > 1 && q % 10 == 0 then trim (q / 10) (p - 1) fuel else (q, p)
          let (q'', p'') := trim q' p'.toNat p'.toNat
          (q'', k', p'')
      else (q, k, p)
    if q == 0 then sign ++ "0."
    else
      let digits := padDigits q p
      if 0 ≤ k then
        let intLen := k.toNat + 1
        sign ++ strTake digits intLen ++ "".pushn '0' (intLen - p) ++ "." ++ strDrop digits intLen
      else
        sign ++ "0." ++ "".pushn '0' ((-k).toNat - 1) ++ digits

/-- `x` in scientific notation with `prec` fractional digits of mantissa: `1.50e+00`. -/
def formatFloatScientific (x : Float) (prec : Nat) : String :=
  if x.isNaN then "nan"
  else if x.isInf then (if x < 0 then "-inf" else "inf")
  else
    let sign := if x < 0 || (x == 0 && x.toBits >>> 63 == 1) then "-" else ""
    let (q, k) :=
      if x == 0 then (0, (0 : Int))
      else
        let (_, m, e) := floatParts x
        let (num, den) := if 0 ≤ e then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
        roundDigits num den (prec + 1)
    let digits := padDigits q (prec + 1)
    let mant := if prec = 0 then strTake digits 1 ++ "." else strTake digits 1 ++ "." ++ strDrop digits 1
    let expAbs := natDigits k.natAbs
    sign ++ mant ++ "e" ++ (if k < 0 then "-" else "+") ++
      (if expAbs.length < 2 then "0" ++ expAbs else expAbs)

/-- The texts of the entries of a float array, as NumPy prints them: positional notation with at most
8 fractional digits, or scientific notation for the whole array when its nonzero finite values reach
`1e16`, go below `1e-4`, or span more than a factor `1000`. -/
def formatFloats (xs : Array Float) : Array String :=
  let finite := (xs.filter fun x => !x.isNaN && !x.isInf && x != 0).map Float.abs
  let useExp :=
    if finite.isEmpty then false
    else
      let mx := finite.foldl max 0
      let mn := finite.foldl min mx
      mx ≥ 1e16 || mn < 1e-4 || mx / mn > 1e3
  if useExp then
    -- A common precision: the most digits needed by an entry, at most 8.
    let prec := xs.foldl (fun acc x =>
      if x.isNaN || x.isInf || x == 0 then acc
      else let (_, _, p) := shortestDigits x; max acc (min 8 (p - 1))) 0
    xs.map (formatFloatScientific · prec)
  else xs.map (formatFloatPositional ·)

/-! ### Formatting entries -/

/-- How the entries of an array print: the texts of all entries at once, and whether they align on
their decimal point (floats) or on the right. -/
class FormatEntry (α : Type u) where
  /-- The texts of the entries. -/
  formatAll : Array α → Array String
  /-- Whether entries align on their decimal point rather than on the right. -/
  alignOnPoint : Bool := false

instance : FormatEntry Float := ⟨formatFloats, true⟩
instance : FormatEntry Float32 := ⟨fun xs => formatFloats (xs.map Float32.toFloat), true⟩
instance : FormatEntry Bool := ⟨fun xs => xs.map fun b => if b then "True" else "False", false⟩
instance : FormatEntry Nat := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry Int := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry Int8 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry Int16 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry Int32 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry Int64 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry UInt8 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry UInt16 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry UInt32 := ⟨fun xs => xs.map toString, false⟩
instance : FormatEntry UInt64 := ⟨fun xs => xs.map toString, false⟩

/-- Pads the texts of the entries to a common width: on the left, or around the decimal point. -/
def alignEntries (alignOnPoint : Bool) (xs : Array String) : Array String :=
  if alignOnPoint then
    let split (s : String) : String × String :=
      match s.splitOn "." with
      | [a, b] => (a, "." ++ b)
      | _ => (s, "")
    let parts := xs.map split
    let wi := parts.foldl (fun w (a, _) => max w a.length) 0
    let wf := parts.foldl (fun w (_, b) => max w b.length) 0
    parts.map fun (a, b) => "".pushn ' ' (wi - a.length) ++ a ++ b ++ "".pushn ' ' (wf - b.length)
  else
    let w := xs.foldl (fun w s => max w s.length) 0
    xs.map fun s => "".pushn ' ' (w - s.length) ++ s

namespace NDArray

universe v

variable {α : Type} [Storage α] [FormatEntry α]

/-- The positions kept along an axis of length `n` when summarizing: all of them, or the first and
last `edge` ones with `none` for the ellipsis. -/
def summarizedPositions (n : Nat) (summarize : Bool) (edge : Nat := 3) : List (Option Nat) :=
  if summarize && n > 2 * edge then
    (List.range edge).map some ++ [none] ++ (List.range edge).map (fun k => some (n - edge + k))
  else (List.range n).map some

/-- The nested-bracket text of an array, with separator `sep` between entries (`" "` for `str`, `","`
for `repr`) and `indent` spaces before continuation lines. -/
def formatNested (a : NDArray α) (sep : String) (indent : Nat) : String :=
  let summarize := a.shape.size > 1000
  -- The texts of all entries, aligned together.
  let texts := alignEntries (FormatEntry.alignOnPoint α) (FormatEntry.formatAll a.toArray)
  let entry (i : List Nat) : String := texts[Shape.flatIndex a.shape i]?.getD ""
  let rec go (prefix_ : List Nat) : Shape → Nat → String
    | [], _ => entry prefix_
    | [n], _ =>
      let items := (summarizedPositions n summarize).map fun
        | some k => entry (prefix_ ++ [k])
        | none => "..."
      "[" ++ (sep ++ (if sep == "," then " " else "")).intercalate items ++ "]"
    | n :: s, depth =>
      let lineSep := (if sep == "," then "," else "") ++ "\n" ++ "".pushn '\n' (s.length - 1) ++
        "".pushn ' ' (indent + depth + 1)
      let items := (summarizedPositions n summarize).map fun
        | some k => go (prefix_ ++ [k]) s (depth + 1)
        | none => "..."
      "[" ++ lineSep.intercalate items ++ "]"
  go [] a.shape 0

/-- NumPy's `str` of an array. -/
instance : ToString (NDArray α) := ⟨fun a => a.formatNested " " 0⟩

/-- NumPy's `repr` of an array. -/
instance : Repr (NDArray α) := ⟨fun a _ => .text ("array(" ++ a.formatNested "," 6 ++ ")")⟩

end NDArray

end Numeric
