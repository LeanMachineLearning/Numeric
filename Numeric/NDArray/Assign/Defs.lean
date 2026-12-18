/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Init

/-!
# The positions and the writes of `put` and `place`

The definitions that the specifications of `put?` and `place?` (`Numeric.NDArray.Assign`) share with
their code (`Numeric.NDArray.Assign.Impl`): the modes of `put` and the position `putPosition` that
each mode gives to an index, and `writeCyclic`, the writes of values taken cyclically at a list of
positions, in order.
-/

@[expose] public section

universe u

namespace Numeric

/-- The modes of `put`. -/
inductive PutMode where
  | raise | wrap | clip
deriving DecidableEq, Repr

/-- The flat position of `put` for the position `i` in an array of `n > 0` entries, or `none` where
NumPy raises. -/
def putPosition (mode : PutMode) (n : Nat) (i : Int) : Option Nat :=
  match mode with
  | .raise => if -(n : Int) ≤ i ∧ i < n then some (if i < 0 then i + n else i).toNat else none
  | .wrap => some (i % n).toNat
  | .clip => some (if i < 0 then 0 else min i.toNat (n - 1))

/-- Writes the values `vs` (cycled) at the flat positions `ps` of the buffer `xs`, in order. -/
def writeCyclic {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α) : Array α :=
  ps.zipIdx.foldl (fun acc (p, r) => if h : 0 < vs.size then acc.set! p (vs[r % vs.size]'(
    Nat.mod_lt _ h)) else acc) xs

theorem size_writeCyclic {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α) :
    (writeCyclic xs ps vs).size = xs.size := by
  unfold writeCyclic
  generalize ps.zipIdx = l
  induction l generalizing xs with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split <;> simp

end Numeric
