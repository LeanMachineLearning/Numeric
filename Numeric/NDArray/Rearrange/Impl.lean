/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort
public import Numeric.NDArray.Affine
public import Numeric.NDArray.Search

/-!
# The code of `lexsort` and `resize`

`lexsortOrderImpl` computes `NDArray.lexsortOrder` (`Numeric.NDArray.Rearrange`, where the
`@[csimp]` theorem `lexsortOrder_eq_lexsortOrderImpl` substitutes it): the same stable sorts, on
arrays (`lexsortStep`), with the merge sort of `Storage.argsortLanes`. `resizeImpl` computes
`NDArray.resize` (`resize_eq_resizeImpl`): the buffer of `a` copied whole as many times as it fits,
then its first entries, each copy a contiguous block (`Storage.cycle`). `nonzeroBoxImpl` computes
`NDArray.nonzeroBox` (`nonzeroBox_eq_nonzeroBoxImpl`) from the positions of the nonzero entries in
the buffer (`Storage.positions`), without building their multi-indices.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

/-- The `m` entries `src[k % n]`, `k < m`, of a buffer with `n > 0` entries: `m / n` copies of its
first `n` entries, then its first `m % n` entries, each copied as a contiguous block. -/
@[inline] def cycle (src : Buf α) (n m : Nat) (hn : n ≤ size src) (hpos : 0 < n) : Buf α :=
  appendSlice (ufold (m / n) (fun _ _ acc => appendSlice acc src 0 n (by lia)) (empty m)) src 0
    (m % n) (by have := Nat.mod_lt m hpos; lia)

theorem toArray_cycle (src : Buf α) (n m : Nat) (hn : n ≤ size src) (hpos : 0 < n) :
    toArray (cycle src n m hn hpos) = Array.ofFn (fun k : Fin m =>
      (toArray src)[k.1 % n]'(by rw [← size_eq]; have := Nat.mod_lt k.1 hpos; lia)) := by
  unfold cycle
  rw [toArray_appendSlice, ufold_eq_fold, toArray_fold_chunks (K := n) (m / n) _
    (fun _ _ r hr => (toArray src)[0 + r]'(by rw [← size_eq]; lia)) (fun _ _ acc => toArray_appendSlice ..)]
  have hm := Nat.div_add_mod' m n
  rw [toArray_empty, Array.empty_append]
  apply Array.ext (by simp; lia)
  intro k h₁ h₂
  simp only [Array.size_append, Array.size_ofFn] at h₁
  rw [Array.getElem_ofFn]
  by_cases hk : k < m / n * n
  · rw [Array.getElem_append_left (by simpa using hk), Array.getElem_ofFn]
    simp
  · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
    have e : k % n = k - m / n * n := by
      have e' : k = m / n * n + (k - m / n * n) := by lia
      conv => lhs; rw [e']
      rw [Nat.mul_add_mod_of_lt (by have := Nat.mod_lt m hpos; lia)]
    simp [e]

theorem size_cycle (src : Buf α) (n m : Nat) (hn : n ≤ size src) (hpos : 0 < n) :
    size (cycle src n m hn hpos) = m := by
  rw [size_eq, toArray_cycle, Array.size_ofFn]

end Storage

namespace NDArray

variable {α : Type u}

/-- One stable sort of `lexsortOrderImpl`: the positions `order` sorted stably by the entries of `k`
at these positions, with `Storage.argsortLanes` on an `Array` (`argsortList`), which skips the merges
of runs already in order since NumPy's orders are total preorders. -/
@[specialize] def lexsortStep [SortOrder α] (order : Array Nat) (k : Array α) : Array Nat :=
  let vals : Array α := order.filterMap fun p => k[p]?
  let perm : Array Nat :=
    @Storage.argsortLanes α (Storage.array α) SortOrder.le true 1 vals.size 1 vals (by simp; rfl)
  perm.map fun r => order[r]?.getD 0

/-- The code of `lexsortOrder`: the same stable sorts, on arrays (`lexsortStep`). -/
@[specialize] def lexsortOrderImpl [SortOrder α] (n : Nat) (keys : List (Array α)) : List Nat :=
  (keys.foldl lexsortStep (Array.range n)).toList

variable [Storage α]

/-- The code of `resize`: the buffer of `a` repeated cyclically (`Storage.cycle`), zeros if `a` is
empty. -/
def resizeImpl [Zero α] (a : NDArray α) (s : Shape) : NDArray α :=
  if h : a.shape.size = 0 then full s 0
  else ⟨s, Storage.cycle a.buf a.shape.size s.size (by rw [a.size_buf]; exact Nat.le_refl _)
    (Nat.pos_of_ne_zero h), Storage.size_cycle ..⟩

@[simp] theorem shape_resizeImpl [Zero α] (a : NDArray α) (s : Shape) : (a.resizeImpl s).shape = s := by
  unfold resizeImpl
  split <;> rfl

/-- The coordinate along an axis of length `n`, of stride `st`, of the entry at row-major
position `k`. -/
@[inline] def coordOf (st n k : Nat) : Nat := k / st % n

/-- The code of `nonzeroBox`: the positions of the nonzero entries in the buffer
(`Storage.positions`), then for each axis the smallest and the largest of their coordinates along
it, computed from the positions. -/
def nonzeroBoxImpl [Truthy α] (a : NDArray α) : Option (List (Nat × Nat)) :=
  let pos := Storage.positions Truthy.isNonzero a.buf
  if pos.isEmpty then none
  else some ((List.range a.ndim).map fun d =>
    let st := Shape.size (a.shape.drop (d + 1))
    let n := a.shape.getD d 0
    (pos.foldl (fun m k => min m (coordOf st n k)) (if h : 0 < pos.size then coordOf st n pos[0] else 0),
      pos.foldl (fun m k => max m (coordOf st n k)) 0))

theorem toArray_resizeImpl [Zero α] (a : NDArray α) (s : Shape) (h : a.shape.size ≠ 0) :
    (a.resizeImpl s).toArray = Array.ofFn (fun k : Fin s.size =>
      a.toArray[k.1 % a.shape.size]'(by
        rw [size_toArray]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h))) := by
  simp only [resizeImpl, h, ↓reduceDIte, toArray, Storage.toArray_cycle]

end NDArray

end Numeric
