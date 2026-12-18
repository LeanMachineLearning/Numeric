/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Storage

/-!
# Loops that stop at the first failure

`uall n p` is `Nat.all n p` (`uall_eq_all`): whether `p i` holds for every `i < n`. It tests
`p 0, p 1, …` in order and stops at the first `i` where `p i` fails, counting with a `UInt32` (or a
`USize`) as `ufold` does. The comparisons of whole arrays (`array_equal`, `allclose`), the check of
`bincount` and the empty selections of `place` use it to read buffers in place.
-/

@[expose] public section

universe u

namespace Numeric

/-- The loop of `uall`, counting with a `USize` from `i`. -/
@[specialize] def uallLoop (n : Nat) (nU : USize) (hnU : nU.toNat = n)
    (p : (i : Nat) → i < n → Bool) (i : USize) : Bool :=
  if h : i < nU then
    if p i.toNat (hnU ▸ USize.lt_iff_toNat_lt.1 h) then uallLoop n nU hnU p (i + 1) else false
  else true
termination_by n - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  have := nU.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by lia)]
  lia

/-- The loop of `uall`, counting with a `UInt32` from `i`: the index passed to `p` is then known to
be a small natural number. -/
@[specialize] def uallLoop32 (n : Nat) (nU : UInt32) (hnU : nU.toNat = n)
    (p : (i : Nat) → i < n → Bool) (i : UInt32) : Bool :=
  if h : i < nU then
    if p i.toNat (hnU ▸ UInt32.lt_iff_toNat_lt.1 h) then uallLoop32 n nU hnU p (i + 1) else false
  else true
termination_by n - i.toNat
decreasing_by
  have := UInt32.lt_iff_toNat_lt.1 h
  have := nU.toNat_lt_size
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by lia)]
  lia

/-- `Nat.all n p` (`uall_eq_all`), stopping at the first `i` where `p i` fails, with a `UInt32`
counter when `n` fits in a `UInt32`, else a `USize` one. -/
@[inline] def uall (n : Nat) (p : (i : Nat) → i < n → Bool) : Bool :=
  if hn : n < UInt32.size then uallLoop32 n n.toUInt32 (UInt32.toNat_ofNat_of_lt' hn) p 0
  else if hn : n < USize.size then uallLoop n n.toUSize (USize.toNat_ofNat_of_lt' hn) p 0
  else Nat.all n p

theorem uallLoop32_eq_true_iff (n : Nat) (nU : UInt32) (hnU : nU.toNat = n)
    (p : (i : Nat) → i < n → Bool) :
    ∀ (k : Nat) (i : UInt32), i.toNat + k = n →
      (uallLoop32 n nU hnU p i = true ↔ ∀ j (hj : j < n), i.toNat ≤ j → p j hj = true)
  | 0, i, hk => by
    rw [uallLoop32]
    have h : ¬ i < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, true_iff]
    intro j hj hij
    lia
  | k + 1, i, hk => by
    rw [uallLoop32]
    have h : i < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hi : (i + 1).toNat = i.toNat + 1 := by
      have := nU.toNat_lt_size
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by lia)]
    simp only [h, ↓reduceDIte]
    split
    · rename_i hp
      rw [uallLoop32_eq_true_iff n nU hnU p k (i + 1) (by lia), hi]
      constructor
      · intro H j hj hij
        by_cases e : j = i.toNat
        · subst e; exact hp
        · exact H j hj (by lia)
      · intro H j hj hij
        exact H j hj (by lia)
    · rename_i hp
      simp only [Bool.false_eq_true, false_iff]
      intro H
      exact hp (H _ _ (Nat.le_refl _))

theorem uallLoop_eq_true_iff (n : Nat) (nU : USize) (hnU : nU.toNat = n)
    (p : (i : Nat) → i < n → Bool) :
    ∀ (k : Nat) (i : USize), i.toNat + k = n →
      (uallLoop n nU hnU p i = true ↔ ∀ j (hj : j < n), i.toNat ≤ j → p j hj = true)
  | 0, i, hk => by
    rw [uallLoop]
    have h : ¬ i < nU := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, true_iff]
    intro j hj hij
    lia
  | k + 1, i, hk => by
    rw [uallLoop]
    have h : i < nU := by rw [USize.lt_iff_toNat_lt]; lia
    have hi : (i + 1).toNat = i.toNat + 1 := by
      have := nU.toNat_lt_size
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by lia)]
    simp only [h, ↓reduceDIte]
    split
    · rename_i hp
      rw [uallLoop_eq_true_iff n nU hnU p k (i + 1) (by lia), hi]
      constructor
      · intro H j hj hij
        by_cases e : j = i.toNat
        · subst e; exact hp
        · exact H j hj (by lia)
      · intro H j hj hij
        exact H j hj (by lia)
    · rename_i hp
      simp only [Bool.false_eq_true, false_iff]
      intro H
      exact hp (H _ _ (Nat.le_refl _))

/-- `uall n p` holds exactly when `p i` holds for every `i < n`. -/
theorem uall_eq_true_iff (n : Nat) (p : (i : Nat) → i < n → Bool) :
    uall n p = true ↔ ∀ i (h : i < n), p i h = true := by
  unfold uall
  split
  · rename_i hn
    rw [uallLoop32_eq_true_iff n _ _ p n 0 (by simp)]
    simp
  · split
    · rename_i hn
      rw [uallLoop_eq_true_iff n _ _ p n 0 (by simp)]
      simp
    · exact Nat.all_eq_true_iff_forall n p

/-- `uall n p` is `Nat.all n p`. -/
theorem uall_eq_all (n : Nat) (p : (i : Nat) → i < n → Bool) : uall n p = Nat.all n p :=
  Bool.eq_iff_iff.2 ((uall_eq_true_iff n p).trans (Nat.all_eq_true_iff_forall n p).symm)

end Numeric
