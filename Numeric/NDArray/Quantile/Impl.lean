/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort
public import Numeric.NDArray.Reduce

/-!
# The code of the order statistics

`reduceSortedImpl` computes `NDArray.reduceSorted` (`Numeric.NDArray.Quantile`, where the `@[csimp]`
theorem `reduceSorted_eq_reduceSortedImpl` substitutes it): a function of each fiber sorted in
NumPy's order, read from a buffer instead of a list. When the reduced axes are consecutive (one
axis, or all of them), the fibers are the lanes of the buffer of the array, seen as
`outer × mid × inner` entries, and `Storage.sortLanes` sorts them all in one pass, in place; the
statistic reads each sorted lane where it lies. Other masks sort each fiber.
-/

public section

namespace Numeric

open Shape

namespace NDArray

variable {α : Type} [Storage α] [SortOrder α]

/-- `G` of the entries of the buffer of `f` sorted in NumPy's order. -/
@[specialize] def sortedApply {β : Type} (G : (n : Nat) → ((k : Nat) → k < n → α) → β) (f : NDArray α) : β :=
  let n := Storage.size f.buf
  let t := Storage.sortLanes SortOrder.le true 1 n 1 f.buf (by simp [n])
  G n fun k hk => Storage.get t k (by rw [Storage.size_sortLanes]; exact hk)

/-- The code of `reduceSorted`: when the reduced axes are consecutive, the lanes of the block are
sorted in one pass (`Storage.sortLanes`) and `G` reads each sorted lane in place; otherwise each
fiber is sorted (`sortedApply`). -/
@[specialize] def reduceSortedImpl {β : Type} [Storage β] (F : List α → β) (G : (n : Nat) → ((k : Nat) → k < n → α) → β)
    (_hG : ∀ xs : List α, G xs.length (fun k hk => xs[k]) = F xs) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  let pc := maskBlock m
  if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
    let O := blockOuter a.shape pc.1
    let C := blockMid a.shape pc.1 pc.2
    let D := blockInner a.shape pc.1 pc.2
    have hs : Storage.size a.buf = O * C * D := by rw [a.size_buf, size_eq_block]
    let s := Storage.sortLanes SortOrder.le true O C D a.buf hs
    have hss : Storage.size s = O * C * D := by rw [Storage.size_sortLanes, hs]
    ⟨reduceShape m a.shape keepdims,
      Storage.ofFn (O * D) fun p => G C fun k hk =>
        Storage.get s (Storage.lanePos C D (p.1 / D) (p.1 % D) k) (by
          rw [hss]
          have hp : p.1 < O * D := p.isLt
          generalize p.1 = q at hp ⊢
          have hD : 0 < D := Nat.pos_of_ne_zero fun h => by
            rw [h, Nat.mul_zero] at hp; exact Nat.not_lt_zero _ hp
          exact Storage.lanePos_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp))
            (Nat.mod_lt _ hD) hk),
      by rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims]⟩
  else a.reduce (sortedApply G) m hm keepdims

end NDArray

end Numeric
