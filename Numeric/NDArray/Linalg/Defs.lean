/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast

/-!
# The multi-indices of a batched matrix product

`matmulLeftIndex` and `matmulRightIndex` are the multi-indices of the factors that the entry `J` of
a batched matrix product reads, with their bounds (`inBounds_matmulLeftIndex`,
`inBounds_matmulRightIndex`). The specification `matmulCore` (`Numeric.NDArray.Linalg`) and the
theorem giving the entries of its code (`getElem_matmulCoreImpl`,
`Numeric.Properties.NDArray.Linalg.Impl`) both use them.
-/

@[expose] public section

universe u

namespace Numeric

open Shape

theorem InBounds.take_append {J : List Nat} {s t : Shape} (h : InBounds J (s ++ t)) :
    InBounds (J.take s.length) s := by
  have hl := h.length_eq
  rw [← List.take_append_drop s.length J] at h
  exact h.append_left (by simp [List.length_append] at hl; simp; lia)

theorem InBounds.drop_append {J : List Nat} {s t : Shape} (h : InBounds J (s ++ t)) :
    InBounds (J.drop s.length) t := by
  have hl := h.length_eq
  rw [← List.take_append_drop s.length J] at h
  exact h.append_right (by simp [List.length_append] at hl; simp; lia)

/-- The entries of a valid multi-index of a shape `[p, q]`. -/
theorem InBounds.pair {J : List Nat} {p q : Nat} (h : InBounds J [p, q]) :
    J.getD 0 0 < p ∧ J.getD 1 0 < q := by
  match J, h with
  | [i, l], h => exact ⟨h.1, h.2.1⟩

namespace NDArray

/-- The multi-index of the first factor of a batched matrix product, for the output multi-index
`J`: batch coordinates broadcast to the batch shape `A`, row `i`, column `k`. -/
def matmulLeftIndex (A batch : Shape) (J : List Nat) (k : Nat) : List Nat :=
  broadcastIndex A (J.take batch.length) ++ [(J.drop batch.length).getD 0 0, k]

/-- The multi-index of the second factor of a batched matrix product, for the output multi-index
`J`: batch coordinates broadcast to the batch shape `B`, row `k`, column `l`. -/
def matmulRightIndex (B batch : Shape) (J : List Nat) (k : Nat) : List Nat :=
  broadcastIndex B (J.take batch.length) ++ [k, (J.drop batch.length).getD 1 0]

theorem inBounds_matmulLeftIndex {A B batch : Shape} {p n q : Nat}
    (hbatch : broadcastShapes A B = some batch) {J : List Nat} (hJ : InBounds J (batch ++ [p, q]))
    {k : Nat} (hk : k < n) : InBounds (matmulLeftIndex A batch J k) (A ++ [p, n]) :=
  inBounds_append (inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes hbatch).1 hJ.take_append)
    ⟨hJ.drop_append.pair.1, hk, trivial⟩

theorem inBounds_matmulRightIndex {A B batch : Shape} {p n q : Nat}
    (hbatch : broadcastShapes A B = some batch) {J : List Nat} (hJ : InBounds J (batch ++ [p, q]))
    {k : Nat} (hk : k < n) : InBounds (matmulRightIndex B batch J k) (B ++ [n, q]) :=
  inBounds_append (inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes hbatch).2 hJ.take_append)
    ⟨hk, hJ.drop_append.pair.2, trivial⟩

end NDArray

end Numeric
