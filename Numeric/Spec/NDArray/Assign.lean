/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Assign
import all Numeric.NDArray.Assign
import all Numeric.NDArray.Basic

/-!
# Properties of `Numeric.NDArray.Assign`

* `putPosition_lt`: the positions of `put` lie in the array.
* `writeCyclic_append`: the writes of `put` and `place` happen in order, so that the last write to a
  position wins; `getElem_writeCyclic_of_not_mem`: the other entries are unchanged.
* `put?_eq`, `place?_eq`: `put?` and `place?` are `writeCyclic` at their positions.
-/

public section

universe u

namespace Numeric

theorem putPosition_lt {mode : PutMode} {n : Nat} (hn : 0 < n) {i : Int} {p : Nat}
    (h : putPosition mode n i = some p) : p < n := by
  cases mode with
  | raise =>
    simp only [putPosition] at h
    split at h
    · cases h; split <;> lia
    · cases h
  | wrap =>
    simp only [putPosition, Option.some.injEq] at h
    have h1 := Int.emod_nonneg i (b := (n : Int)) (by lia)
    have h2 := Int.emod_lt_of_pos i (b := (n : Int)) (by lia)
    lia
  | clip =>
    simp only [putPosition, Option.some.injEq] at h
    split at h <;> lia

namespace NDArray

/-- The writes happen in order: the last position is written last. -/
theorem size_foldl_writes {α : Type u} (vs : Array α) : ∀ (l : List (Nat × Nat)) (acc : Array α),
    (l.foldl (fun acc (x : Nat × Nat) =>
      if h : 0 < vs.size then acc.set! x.1 (vs[x.2 % vs.size]'(Nat.mod_lt _ h)) else acc) acc).size =
      acc.size
  | [], _ => rfl
  | x :: l, acc => by
    simp only [List.foldl_cons]
    rw [size_foldl_writes vs l]
    split <;> simp

theorem writeCyclic_append {α : Type u} (xs : Array α) (ps : List Nat) (q : Nat) (vs : Array α)
    (hv : 0 < vs.size) :
    writeCyclic xs (ps ++ [q]) vs = (writeCyclic xs ps vs).set! q (vs[ps.length % vs.size]'(
      Nat.mod_lt _ hv)) := by
  unfold writeCyclic
  rw [List.zipIdx_append, List.foldl_append]
  simp [hv]

theorem getElem_foldl_writes_of_not_mem {α : Type u} (vs : Array α) (p : Nat) :
    ∀ (l : List (Nat × Nat)) (acc : Array α), (∀ x ∈ l, x.1 ≠ p) → (h : p < acc.size) →
      (l.foldl (fun acc (x : Nat × Nat) =>
        if h : 0 < vs.size then acc.set! x.1 (vs[x.2 % vs.size]'(Nat.mod_lt _ h)) else acc) acc)[p]'(by
          rw [size_foldl_writes]; exact h) = acc[p]
  | [], _, _, _ => rfl
  | x :: l, acc, hl, h => by
    simp only [List.foldl_cons]
    rw [getElem_foldl_writes_of_not_mem vs p l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (by split <;> simp [h])]
    split
    · simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne _ (hl x List.mem_cons_self)
    · rfl

/-- An entry at a position that is not written is unchanged. -/
theorem getElem_writeCyclic_of_not_mem {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α)
    (p : Nat) (hp : p ∉ ps) (h : p < (writeCyclic xs ps vs).size) :
    (writeCyclic xs ps vs)[p] = xs[p]'(by rwa [size_writeCyclic] at h) := by
  unfold writeCyclic
  apply getElem_foldl_writes_of_not_mem
  intro x hx he
  apply hp
  obtain ⟨hi, hx1⟩ := List.mem_zipIdx' hx
  rw [← he, hx1]
  exact List.getElem_mem hi

variable {α : Type u} [Storage α]

/-- `put?` with positions and values, in a nonempty array, writes the values at the positions. -/
theorem put?_eq (a : NDArray α) (ind : List Int) (v : NDArray α) (mode : PutMode)
    (hi : ind ≠ []) (ha : a.toArray.size ≠ 0) (hv : v.toArray.size ≠ 0) {ps : List Nat}
    (hps : ind.mapM (putPosition mode a.toArray.size) = some ps) :
    a.put? ind v mode = some (ofArray a.shape (writeCyclic a.toArray ps v.toArray)
      (by rw [size_writeCyclic, size_toArray])) := by
  have hi' : ind.isEmpty = false := by cases ind <;> simp_all
  have ha' : a.shape.size ≠ 0 := by simpa using ha
  have hv' : v.shape.size ≠ 0 := by simpa using hv
  have hps' : ind.mapM (putPosition mode a.shape.size) = some ps := by simpa using hps
  simp [put?, hi', ha', hv', hps']

/-- `place?` with a mask of the right size writes the values at the positions where it is true. -/
theorem place?_eq (a : NDArray α) (mask : NDArray Bool) (vals : NDArray α)
    (hm : mask.toArray.size = a.toArray.size)
    (hv : ((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false).isEmpty = true ∨
      vals.toArray.size ≠ 0) :
    a.place? mask vals = some (ofArray a.shape (writeCyclic a.toArray
      ((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false) vals.toArray)
      (by rw [size_writeCyclic, size_toArray])) := by
  unfold place?
  have hc : (!((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false).isEmpty &&
      decide (vals.toArray.size = 0)) = false := by
    rcases hv with hv | hv
    · rw [hv]; rfl
    · simp only [hv, decide_false, Bool.and_false]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte]

end NDArray

end Numeric
