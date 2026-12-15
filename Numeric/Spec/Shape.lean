/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Shape
import all Numeric.Shape

/-!
# Properties of `Numeric.Shape`

The theorems about the definitions of `Numeric.Shape`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.Shape`.
-/

public section


namespace Numeric

namespace Shape

end Shape

/-- The only valid multi-index of a shape whose axes all have length one is the list of zeros. -/
theorem InBounds.eq_replicate_zero {i : List Nat} {k : Nat} (h : InBounds i (List.replicate k 1)) :
    i = List.replicate k 0 := by
  induction k generalizing i with
  | zero => cases i <;> simp_all [List.replicate]
  | succ k ih =>
    cases i with
    | nil => simp [List.replicate] at h
    | cons a i =>
      simp only [List.replicate, inBounds_cons_cons] at h
      simp [List.replicate, ih h.2]
      lia

namespace Shape

/-- The row-major position in `s ++ t` of the multi-index `i ++ j`. -/
theorem flatIndex_append {s t : Shape} {i j : List Nat} (h : i.length = s.length) :
    flatIndex (s ++ t) (i ++ j) = flatIndex s i * size t + flatIndex t j := by
  induction s generalizing i with
  | nil => cases i <;> simp_all
  | cons n s ih =>
    cases i with
    | nil => simp at h
    | cons x i =>
      simp only [List.cons_append, flatIndex_cons_cons, ih (by simpa using h), size_append]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem size_pos_of_lt {s : Shape} {k : Nat} (h : k < size s) : 0 < size s := by lia

theorem flatIndex_injective {s : Shape} {i j : List Nat} (hi : InBounds i s) (hj : InBounds j s)
    (h : flatIndex s i = flatIndex s j) : i = j := by
  rw [← unflattenIndex_flatIndex hi, ← unflattenIndex_flatIndex hj, h]

theorem getElem_indices (s : Shape) (k : Nat) (h : k < (indices s).length) :
    (indices s)[k] = unflattenIndex s k := by
  simp [indices]

theorem mem_indices {s : Shape} {i : List Nat} : i ∈ indices s ↔ InBounds i s := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact inBounds_unflattenIndex hk
  · intro h
    exact ⟨flatIndex s i, flatIndex_lt h, unflattenIndex_flatIndex h⟩

theorem nodup_indices (s : Shape) : (indices s).Nodup := by
  unfold indices List.Nodup
  rw [List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun {a b} ha hb hab heq => hab ?_
  rw [List.mem_range] at ha hb
  rw [← flatIndex_unflattenIndex ha, ← flatIndex_unflattenIndex hb, heq]

end Shape

end Numeric
