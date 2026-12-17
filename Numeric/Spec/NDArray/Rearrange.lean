/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Rearrange
public import Numeric.Spec.NDArray.Sort
import all Numeric.NDArray.Rearrange
import all Numeric.NDArray.Basic

/-!
# Properties of `Numeric.NDArray.Rearrange`

* `lexsortOrder_perm`: `lexsort` returns a permutation of the positions, computed by one stable sort
  per key (`lexsort?_eq`).
* `getElem_resize`: the entry of `resize` at `j` is the entry of `a`, in row-major order, at the
  position of `j` modulo the number of entries of `a`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem map_getD_range (l : List Nat) : (List.range l.length).map (l.getD · 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

omit [Storage α] in
/-- One step of `lexsortOrder` permutes the positions. -/
theorem lexsortStep_perm [SortOrder α] (k : Array α) (order : List Nat) (hk : ∀ p ∈ order, p < k.size) :
    ((argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map fun r => order.getD r 0).Perm
      order := by
  have hl : (order.filterMap fun p => k[p]?).length = order.length := by
    rw [List.length_filterMap_eq_countP, List.countP_eq_length]
    intro p hp
    simp [hk p hp]
  have h := (argsortList_perm SortOrder.le (order.filterMap fun p => k[p]?)).map
    fun r => order.getD r 0
  rw [hl, map_getD_range] at h
  exact h

omit [Storage α] in
/-- `lexsortOrder` is a permutation of the positions, when every key has an entry at each
position. -/
theorem lexsortOrder_perm [SortOrder α] (n : Nat) (keys : List (Array α))
    (hk : ∀ k ∈ keys, k.size = n) : (lexsortOrder n keys).Perm (List.range n) := by
  unfold lexsortOrder
  suffices h : ∀ (order : List Nat), order.Perm (List.range n) →
      (keys.foldl (fun order k => (argsortList SortOrder.le (order.filterMap fun p => k[p]?)).map
        fun r => order.getD r 0) order).Perm (List.range n) from h _ (List.Perm.refl _)
  induction keys with
  | nil => intro order h; exact h
  | cons k ks ih =>
    intro order h
    simp only [List.foldl_cons]
    apply ih (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk'))
    refine (lexsortStep_perm k order fun p hp => ?_).trans h
    have := (h.mem_iff).1 hp
    rw [hk k List.mem_cons_self]
    simpa using this

/-- `lexsort?` of valid keys is the order `lexsortOrder`. -/
theorem lexsort?_eq [SortOrder α] (k : NDArray α) (ks : List (NDArray α))
    (h : (k :: ks).all (fun x => x.ndim == 1 && x.shape == k.shape) = true) :
    lexsort? (k :: ks) = some (ofArray [(lexsortOrder (k.shape.getD 0 0)
      ((k :: ks).map (·.toArray))).length] (lexsortOrder (k.shape.getD 0 0)
        ((k :: ks).map (·.toArray))).toArray (by simp)) := by
  unfold lexsort?
  simp only [h, ↓reduceIte]

@[simp] theorem shape_resize [Zero α] (a : NDArray α) (s : Shape) : (a.resize s).shape = s := by
  unfold resize
  split <;> rfl

/-- The entries of `resize` repeat those of `a` in row-major order. -/
theorem getElem_resize [Zero α] (a : NDArray α) (s : Shape) (h0 : a.shape.size ≠ 0) (j : List Nat)
    (hj : InBounds j (a.resize s).shape) :
    (a.resize s)[j] = a.toArray[flatIndex s j % a.shape.size]'(by
      rw [size_toArray]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)) := by
  have e : a.resize s = ofArray s (Array.ofFn fun k : Fin s.size =>
      a.toArray[k.1 % a.shape.size]'(by
        rw [size_toArray]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0))) (by simp) := by
    simp [resize, h0]
  rw [getElem_of_eq e, getElem_ofArray]
  simp

/-- `resize` of an empty array is zeros. -/
theorem resize_of_empty [Zero α] (a : NDArray α) (s : Shape) (h0 : a.shape.size = 0) :
    a.resize s = full s 0 := by
  simp [resize, h0]

end NDArray

end Numeric
