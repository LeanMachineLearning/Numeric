/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.ForLean.List

/-!
# Arrays

Facts about `Array`: pushes, writes and their sizes, and the folds over lists that write to an
array.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core and the other files of `Numeric/ForLean`. They are named in
core's namespaces (`Array`, and `List` for the folds over lists), as candidates for Lean core.
-/

@[expose] public section

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

namespace List

/-- A fold whose steps keep the size of an array keeps the size of the initial array. -/
theorem size_foldl_eq_size_of_size_eq (xs : List β) (step : Array γ → β → Array γ)
    (h : ∀ acc b, (step acc b).size = acc.size) (init : Array γ) :
    (xs.foldl step init).size = init.size := by
  induction xs generalizing init with
  | nil => rfl
  | cons b xs ih => rw [List.foldl_cons, ih, h]

/-- A fold whose steps all give arrays of size `n`, from an array of size `n`, has size `n`. -/
theorem size_foldl_eq_of_size_eq {n : Nat} (xs : List β)
    (step : Array γ → β → Array γ) (h : ∀ acc b, (step acc b).size = n) (init : Array γ)
    (hi : init.size = n) : (xs.foldl step init).size = n := by
  induction xs generalizing init with
  | nil => exact hi
  | cons b xs ih => rw [List.foldl_cons]; exact ih _ (h _ _)

/-- Writing, for each pair `(p, k)` of `l`, the entry `k % vs.size` of `vs` at position `p` (nothing
when `vs` is empty) does not change the entries at the positions `p` that `l` does not write. -/
theorem getElem_foldl_set!_of_forall_ne {α : Type u} (vs : Array α) (p : Nat) :
    ∀ (l : List (Nat × Nat)) (acc : Array α), (∀ x ∈ l, x.1 ≠ p) → (h : p < acc.size) →
      (l.foldl (fun acc (x : Nat × Nat) =>
        if h : 0 < vs.size then acc.set! x.1 (vs[x.2 % vs.size]'(Nat.mod_lt _ h)) else acc)
          acc)[p]'(by
          rw [size_foldl_eq_size_of_size_eq _ _ (fun _ _ => by split <;> simp)]; exact h) =
        acc[p]
  | [], _, _, _ => rfl
  | x :: l, acc, hl, h => by
    simp only [List.foldl_cons]
    rw [getElem_foldl_set!_of_forall_ne vs p l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (by split <;> simp [h])]
    split
    · simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne _ (hl x List.mem_cons_self)
    · rfl

/-- Adding one at each value of `xs` adds to the entry `v` the number of occurrences of `v`. -/
theorem getElem_foldl_modify_add_one (xs : List Nat) (v : Nat) :
    ∀ (init : Array Nat) (hv : v < init.size),
      (xs.foldl (fun acc u => acc.modify u (· + 1)) init)[v]'(by
        rwa [size_foldl_eq_size_of_size_eq _ _ (fun _ _ => Array.size_modify ..)]) =
        init[v] + xs.count v := by
  induction xs with
  | nil => intro init hv; simp
  | cons u xs ih =>
    intro init hv
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using hv), Array.getElem_modify, List.count_cons]
    split <;> simp_all <;> lia

/-- Adding one at each value of `L` below the size of `init` adds to the sum the number of these
values. -/
theorem sum_toList_foldl_modify_add_one (L : List Nat) : ∀ (init : Array Nat),
    (L.foldl (fun acc v => acc.modify v (· + 1)) init).toList.sum =
      init.toList.sum + L.countP (· < init.size) := by
  induction L with
  | nil => intro init; simp
  | cons v L ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih, Array.size_modify, List.countP_cons]
    have : (init.modify v (· + 1)).toList.sum =
        init.toList.sum + if v < init.size then 1 else 0 := by
      rw [Array.toList_modify]
      by_cases hv : v < init.size
      · obtain ⟨l₁, a, l₂, he, -, hm⟩ :=
          List.exists_of_modify (· + 1) (l := init.toList) (i := v) (by simpa using hv)
        rw [hm, he]
        simp [hv]
        lia
      · rw [List.modify_eq_self (by simp; lia)]
        simp [hv]
    rw [this]
    split <;> simp_all <;> lia

end List

namespace Array

/-- A position where `xs.getD · false` is true is below the size of `xs`. -/
theorem lt_size_of_getD_eq_true {xs : Array Bool} {p : Nat} (h : xs.getD p false = true) :
    p < xs.size := by
  rcases Nat.lt_or_ge p xs.size with hp | hp
  · exact hp
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hp] at h

/-- Pushing four entries appends them. -/
theorem push_push_push_push_eq_append (xs : Array α) (x0 x1 x2 x3 : α) :
    (((xs.push x0).push x1).push x2).push x3 = xs ++ #[x0, x1, x2, x3] := by
  simp only [← Array.append_singleton, Array.append_assoc]
  rfl

end Array
