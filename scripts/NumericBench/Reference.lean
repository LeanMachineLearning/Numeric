import Numeric

/-!
# Reference loops

Loops over `FloatArray`s written directly, without Numeric's arrays around them: copying, adding
two arrays, and summing with one accumulator. `numeric-bench reference` times them, so that the
benchmarks can tell what Lean's compiled code reaches on this machine apart from what Numeric's
own code reaches. They are not part of the library and have no theorems.
-/

namespace NumericBench.Reference

/-- The `FloatArray` `0, 1, …, n - 1`. -/
def iota (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for i in [0:n] do
    a := a.push i.toFloat
  return a

/-- Appends `a[i], …, a[n - 1]` to `c`. -/
def copyLoop (a : FloatArray) (n : USize) (ha : n.toNat ≤ a.size) (i : USize) (c : FloatArray) :
    FloatArray :=
  if h : i < n then
    have hi : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp h
    copyLoop a n ha (i + 1) (c.push (a.uget i (by lia)))
  else c
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_add_of_lt (by have := n.toNat_lt_two_pow_numBits; simp; lia)]
  simp; lia

/-- Appends `a[i] + b[i], …` up to `n` to `c`. -/
def addLoop (a b : FloatArray) (n : USize) (ha : n.toNat ≤ a.size) (hb : n.toNat ≤ b.size)
    (i : USize) (c : FloatArray) : FloatArray :=
  if h : i < n then
    have hi : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp h
    addLoop a b n ha hb (i + 1) (c.push (a.uget i (by lia) + b.uget i (by lia)))
  else c
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_add_of_lt (by have := n.toNat_lt_two_pow_numBits; simp; lia)]
  simp; lia

/-- `s + a[i] + … + a[n - 1]`, from left to right: one accumulator. -/
def sumLoop (a : FloatArray) (n : USize) (ha : n.toNat ≤ a.size) (i : USize) (s : Float) : Float :=
  if h : i < n then
    have hi : i.toNat < n.toNat := USize.lt_iff_toNat_lt.mp h
    sumLoop a n ha (i + 1) (s + a.uget i (by lia))
  else s
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_add_of_lt (by have := n.toNat_lt_two_pow_numBits; simp; lia)]
  simp; lia

/-- The size of `a` as a `USize`, with its bound. -/
def usize (a : FloatArray) : {n : USize // n.toNat ≤ a.size} :=
  ⟨a.size.toUSize, by simp [Nat.toUSize]; exact Nat.mod_le _ _⟩

/-- Runs the reference loop `name` once on the inputs; the result goes to `out`. Returns `false`
for an unknown name. -/
def run (name : String) (a b : FloatArray) (out : IO.Ref FloatArray) (acc : IO.Ref Float) :
    IO Bool := do
  let ⟨n, ha⟩ := usize a
  match name with
  | "copy" => out.set (copyLoop a n ha 0 (FloatArray.emptyWithCapacity a.size)); return true
  | "add" =>
    if hb : n.toNat ≤ b.size then
      out.set (addLoop a b n ha hb 0 (FloatArray.emptyWithCapacity a.size)); return true
    else return false
  | "sum" => acc.set (sumLoop a n ha 0 0); return true
  | _ => return false

end NumericBench.Reference
