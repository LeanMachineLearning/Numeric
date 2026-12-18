/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg.Defs
public import Numeric.NDArray.Linalg.Impl
import all Numeric.NDArray.Linalg.Impl
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Linalg.Impl`

`getElem_matmulCoreImpl`: the entries of `matmulCoreImpl`, the code of the batched matrix product,
are those of the specification `matmulCore` (`Numeric.NDArray.Linalg`), whose `@[csimp]` theorem
`matmulCore_eq_matmulCoreImpl` it proves. They come from `Storage.toArray_matmulBuf`, at the offsets
of the matrices in the buffers of the factors.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem broadcastIndexAux_append {s t : Shape} {j k : List Nat} (h : j.length = s.length) :
    broadcastIndexAux (s ++ t) (j ++ k) = broadcastIndexAux s j ++ broadcastIndexAux t k := by
  induction s generalizing j with
  | nil => cases j <;> simp_all [broadcastIndexAux]
  | cons a s ih =>
    cases j with
    | nil => simp at h
    | cons x j => simp [broadcastIndexAux, ih (by simpa using h)]

theorem broadcastIndex_append_pair {A : Shape} {p n : Nat} {B' : List Nat} {i k : Nat}
    (hlen : A.length ≤ B'.length) (hi : i < p) (hk : k < n) :
    broadcastIndex (A ++ [p, n]) (B' ++ [i, k]) = broadcastIndex A B' ++ [i, k] := by
  unfold broadcastIndex
  have e : (B' ++ [i, k]).length - (A ++ [p, n]).length = B'.length - A.length := by simp
  rw [e, List.drop_append_of_le_length (by lia), broadcastIndexAux_append (by simp; lia)]
  congr 1
  simp only [broadcastIndexAux, List.cons.injEq, and_true]
  constructor
  · split <;> lia
  · split <;> lia

theorem flatIndex_append_pair {batch : Shape} {p n : Nat} {B' : List Nat} {i k : Nat}
    (hlen : B'.length = batch.length) :
    flatIndex (batch ++ [p, n]) (B' ++ [i, k]) = (flatIndex batch B' * p + i) * n + k := by
  have e1 : batch ++ [p, n] = (batch ++ [p]) ++ [n] := by simp
  have e2 : B' ++ [i, k] = (B' ++ [i]) ++ [k] := by simp
  rw [e1, e2, flatIndex_append_singleton (by simp [hlen]), flatIndex_append_singleton hlen]

theorem buf_getElem_eq (a : NDArray α) {i : List Nat} (hi : InBounds i a.shape) {k : Nat}
    (hk : k = flatIndex a.shape i) (h : k < (Storage.toArray a.buf).size) :
    (Storage.toArray a.buf)[k] = a[i] := by
  subst hk
  exact (getElem_eq_toArray a i hi).symm

@[simp] theorem shape_matmulCoreImpl [Add α] [Mul α] [Zero α] (a b : NDArray α)
    (A B batch : Shape) (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) :
    (matmulCoreImpl a b A B batch p n q ha hb hbatch).shape = batch ++ [p, q] := by rfl

/-- The entries of `matmulCoreImpl`: those of the specification `matmulCore`. -/
theorem getElem_matmulCoreImpl [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) (J : List Nat)
    (hJ : InBounds J (matmulCoreImpl a b A B batch p n q ha hb hbatch).shape) :
    (matmulCoreImpl a b A B batch p n q ha hb hbatch)[J] =
      Fin.foldl n (fun acc k =>
        acc + a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch
          (show InBounds J (batch ++ [p, q]) by simpa using hJ) k.2) *
          b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch
            (show InBounds J (batch ++ [p, q]) by simpa using hJ) k.2)) 0 := by
  have hJ' : InBounds J (batch ++ [p, q]) := hJ
  -- Split `J` into its batch coordinates `B'` and its row and column `i`, `l`.
  have hB' := hJ'.take_append
  have hil := hJ'.drop_append
  generalize hB'def : J.take batch.length = B' at hB'
  obtain ⟨i, l, hil_eq⟩ : ∃ i l, J.drop batch.length = [i, l] := by
    match h : J.drop batch.length, hil with
    | [i, l], _ => exact ⟨i, l, rfl⟩
  rw [hil_eq] at hil
  have hJeq : J = B' ++ [i, l] := by rw [← hB'def, ← hil_eq, List.take_append_drop]
  have hlen : B'.length = batch.length := hB'.length_eq
  have hi : i < p := hil.1
  have hl : l < q := hil.2.1
  have hβ : flatIndex batch B' < batch.size := flatIndex_lt hB'
  have hAB := broadcastsTo_of_broadcastShapes hbatch
  -- The position of `J`: the product `β`, the row `i` and the column `l` of the kernel.
  have hflat : flatIndex (batch ++ [p, q]) J = flatIndex batch B' * (p * q) + (i * q + l) := by
    rw [hJeq, flatIndex_append_pair hlen, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hil' : i * q + l < p * q := Nat.mul_add_lt_mul_of_lt_of_lt' hi hl
  have hdiv : flatIndex (batch ++ [p, q]) J / (p * q) = flatIndex batch B' := by
    rw [hflat, Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hil',
      Nat.zero_add]
  have hmod : flatIndex (batch ++ [p, q]) J % (p * q) = i * q + l := by
    rw [hflat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hil']
  have hrow : (i * q + l) / q = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hl, Nat.zero_add]
  have hcol : (i * q + l) % q = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  rw [getElem_eq_toArray]
  unfold matmulCoreImpl toArray
  simp only [Storage.toArray_matmulBuf, Array.getElem_ofFn]
  congr 1
  funext acc k
  congr 2
  · -- The entry of the first factor.
    have hlA : (broadcastIndex A B').length = A.length :=
      (inBounds_broadcastIndex hAB.1 hB').length_eq
    refine Storage.get_congr ?_ _ _
    rw [hdiv, hmod, hrow, batchPosFast_eq hAB.1 hβ, ha]
    simp only [batchPos, unflattenIndex_flatIndex hB', matmulLeftIndex, hB'def, hil_eq,
      List.getD_cons_zero, flatIndex_append_pair hlA, Nat.add_mul, Nat.mul_assoc]
  · -- The entry of the second factor.
    have hlB : (broadcastIndex B B').length = B.length :=
      (inBounds_broadcastIndex hAB.2 hB').length_eq
    refine Storage.get_congr ?_ _ _
    rw [hdiv, hmod, hcol, batchPosFast_eq hAB.2 hβ, hb]
    simp only [batchPos, unflattenIndex_flatIndex hB', matmulRightIndex, hB'def, hil_eq,
      List.getD_cons_succ, List.getD_cons_zero, flatIndex_append_pair hlB, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

end NDArray

end Numeric
