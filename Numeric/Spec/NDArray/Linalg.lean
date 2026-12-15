/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg
import all Numeric.NDArray.Linalg
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Linalg`

The theorems about the definitions of `Numeric.NDArray.Linalg`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Linalg`.
-/

public section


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

/-- A shape with at least two axes is its batch shape followed by its last two axes. -/
theorem eq_take_append_pair (s : Shape) (h : 2 ≤ s.length) :
    s = s.take (s.length - 2) ++ [s.getD (s.length - 2) 0, s.getD (s.length - 1) 0] := by
  conv => lhs; rw [← List.take_append_drop (s.length - 2) s]
  congr 1
  have hd : (s.drop (s.length - 2)).length = 2 := by simp; lia
  apply List.ext_getElem (by simp [hd])
  intro i h1 h2
  simp only [List.getElem_drop]
  have : i = 0 ∨ i = 1 := by simp at h2; lia
  rcases this with rfl | rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s.length - 2 < s.length by lia)]
  · have e : s.length - 2 + 1 = s.length - 1 := by lia
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s.length - 1 < s.length by lia), e]

namespace NDArray

variable {α : Type u} [Storage α]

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

theorem getElem_matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) (J : List Nat)
    (hJ : InBounds J (matmulCore a b A B batch p n q ha hb hbatch).shape) :
    (matmulCore a b A B batch p n q ha hb hbatch)[J] =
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
  -- The position of `J` and the row of the kernel.
  have hflat : flatIndex (batch ++ [p, q]) J = (flatIndex batch B' * p + i) * q + l := by
    rw [hJeq, flatIndex_append_pair hlen]
  have hpos : 0 < q := by lia
  have hp : 0 < p := by lia
  rw [getElem_eq_toArray]
  unfold matmulCore toArray
  simp only [Storage.toArray_ofFn2, Array.getElem_ofFn]
  have hdiv : flatIndex (batch ++ [p, q]) J / q = flatIndex batch B' * p + i := by
    rw [hflat, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hl, Nat.zero_add]
  have hmod : flatIndex (batch ++ [p, q]) J % q = l := by
    rw [hflat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have hRp : (flatIndex batch B' * p + i) / p = flatIndex batch B' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hi, Nat.zero_add]
  simp only [Storage.get_eq']
  congr 1
  funext acc k
  congr 2
  · -- The entry of the first factor.
    have hk' : InBounds (B' ++ [i, k.val]) (batch ++ [p, n]) := inBounds_append hB' ⟨hi, k.isLt, trivial⟩
    have e : flatIndex (batch ++ [p, q]) J / q * n + k.val =
        flatIndex (batch ++ [p, n]) (B' ++ [i, k.val]) := by
      rw [hdiv, flatIndex_append_pair hlen]
    simp only [e]
    rw [buf_getElem_eq (a.broadcastTo (batch ++ [p, n]) _) (i := B' ++ [i, k.val])
      (by simpa using hk') (by simp), getElem_broadcastTo]
    apply getElem_congr
    rw [ha, broadcastIndex_append_pair (by rw [hlen]; exact (broadcastsTo_of_broadcastShapes hbatch).1.1)
      hi k.isLt]
    simp [matmulLeftIndex, hJeq, hlen]
  · -- The entry of the second factor.
    have hk' : InBounds (B' ++ [k.val, l]) (batch ++ [n, q]) := inBounds_append hB' ⟨k.isLt, hl, trivial⟩
    have e : flatIndex (batch ++ [p, q]) J / q / p * (n * q) + k.val * q +
        flatIndex (batch ++ [p, q]) J % q = flatIndex (batch ++ [n, q]) (B' ++ [k.val, l]) := by
      rw [hdiv, hRp, hmod, flatIndex_append_pair hlen, Nat.add_mul, Nat.mul_assoc]
    simp only [e]
    rw [buf_getElem_eq (b.broadcastTo (batch ++ [n, q]) _) (i := B' ++ [k.val, l])
      (by simpa using hk') (by simp), getElem_broadcastTo]
    apply getElem_congr
    rw [hb, broadcastIndex_append_pair (by rw [hlen]; exact (broadcastsTo_of_broadcastShapes hbatch).2.1)
      k.isLt hl]
    simp [matmulRightIndex, hJeq, hlen]

/-- The product of two matrices: the entry at `[i, l]` is
`a[i, 0] * b[0, l] + ⋯ + a[i, n-1] * b[n-1, l]`, accumulated from `0` from left to right. -/
theorem getElem_matmulCore_matrix [Add α] [Mul α] [Zero α] (a b : NDArray α) (p n q : Nat)
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) (i l : Nat)
    (h : InBounds [i, l] (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self [])).shape) :
    (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self []))[[i, l]] =
      Fin.foldl n (fun acc k =>
        acc + a[[i, k.val]]'(by rw [ha]; exact ⟨h.1, k.2, trivial⟩) *
          b[[k.val, l]]'(by rw [hb]; exact ⟨k.2, h.2.1, trivial⟩)) 0 := by
  rw [getElem_matmulCore]
  rfl

theorem splitLast2?_append : (A : Shape) → (p n : Nat) → splitLast2? (A ++ [p, n]) = some (A, p, n)
  | [], _, _ => rfl
  | [x], p, n => rfl
  | x :: y :: A, p, n => by
    have ih := splitLast2?_append (y :: A) p n
    obtain ⟨z, rest, hzr⟩ : ∃ z rest, A ++ [p, n] = z :: rest := by
      cases A with
      | nil => exact ⟨p, [n], rfl⟩
      | cons a A => exact ⟨a, A ++ [p, n], rfl⟩
    simp only [List.cons_append, hzr] at ih ⊢
    simp [splitLast2?, ih]

/-- On stacks of matrices whose shapes fit, `matmulND?` is `matmulCore`. -/
theorem matmulND?_eq [Add α] [Mul α] [Zero α] {a b : NDArray α} {A B batch : Shape} {p n q : Nat}
    (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) :
    matmulND? a b = some (matmulCore a b A B batch p n q ha hb hbatch) := by
  unfold matmulND?
  split
  · rename_i A' p' n' B' n'' q' ha' hb'
    rw [ha, splitLast2?_append] at ha'
    rw [hb, splitLast2?_append] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at ha' hb'
    obtain ⟨rfl, rfl, rfl⟩ := ha'
    obtain ⟨rfl, rfl, rfl⟩ := hb'
    split
    · split
      · rename_i batch' hbatch'
        rw [hbatch] at hbatch'
        cases hbatch'
        rfl
      · rename_i hbatch'
        rw [hbatch] at hbatch'
        cases hbatch'
    · rename_i hne
      exact absurd rfl hne
  · rename_i hne
    exfalso
    exact hne _ _ _ _ _ _ (by rw [ha, splitLast2?_append]) (by rw [hb, splitLast2?_append])

/-- `matmul?` of two arrays with at least two axes each is `matmulND?`. -/
theorem matmul?_eq_matmulND? [Add α] [Mul α] [Zero α] {a b : NDArray α} (ha : 2 ≤ a.ndim)
    (hb : 2 ≤ b.ndim) : matmul? a b = matmulND? a b := by
  unfold matmul?
  unfold ndim at ha hb
  split <;> simp_all

/-- On two matrices whose shapes fit, `matmul?` returns their product, whose entry at `[i, l]` is
`a[i, 0] * b[0, l] + ⋯ + a[i, n-1] * b[n-1, l]` (`getElem_matmulCore_matrix`). -/
theorem matmul?_matrix [Add α] [Mul α] [Zero α] {a b : NDArray α} {p n q : Nat}
    (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) :
    matmul? a b = some (matmulCore a b [] [] [] p n q ha hb (broadcastShapes_self [])) := by
  rw [matmul?_eq_matmulND? (by simp [ndim, ha]) (by simp [ndim, hb])]
  exact matmulND?_eq ha hb _

/-! ### Tensor contractions -/

theorem unflattenIndex_append {s t : Shape} {I T : Nat} (hI : I < s.size) (hT : T < t.size) :
    unflattenIndex (s ++ t) (I * t.size + T) = unflattenIndex s I ++ unflattenIndex t T := by
  apply flatIndex_injective (s := s ++ t)
  · exact inBounds_unflattenIndex (by
      rw [size_append]
      have : (I + 1) * t.size ≤ s.size * t.size := Nat.mul_le_mul_right _ hI
      rw [Nat.succ_mul] at this
      lia)
  · exact inBounds_append (inBounds_unflattenIndex hI) (inBounds_unflattenIndex hT)
  · rw [flatIndex_unflattenIndex (by
      rw [size_append]
      have : (I + 1) * t.size ≤ s.size * t.size := Nat.mul_le_mul_right _ hI
      rw [Nat.succ_mul] at this
      lia)]
    rw [flatIndex_append (by simp), flatIndex_unflattenIndex hI, flatIndex_unflattenIndex hT]

theorem inBounds_tdLeftIndex {a b : NDArray α} {n : Nat}
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) {i : List Nat} (hi : InBounds i (tdFree1 a n))
    {t : Nat} (ht : t < Shape.size (tdContracted b n)) :
    InBounds (i ++ unflattenIndex (tdContracted b n) t) a.shape := by
  rw [tdShape_left a b n h]
  exact inBounds_append hi (inBounds_unflattenIndex ht)

theorem inBounds_tdRightIndex {b : NDArray α} {n : Nat} {j : List Nat}
    (hj : InBounds j (tdFree2 b n)) {t : Nat} (ht : t < Shape.size (tdContracted b n)) :
    InBounds (unflattenIndex (tdContracted b n) t ++ j) b.shape := by
  rw [tdShape_right b n]
  exact inBounds_append (inBounds_unflattenIndex ht) hj

theorem unflattenIndex_pair {M N I J : Nat} (hJ : J < N) : unflattenIndex [M, N] (I * N + J) = [I, J] := by
  have hN : 0 < N := by lia
  simp [unflattenIndex_cons, Nat.add_comm (I * N), Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hJ,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hJ]

/-- The entry of `tensordot` at `i ++ j` is the sum, in the row-major order of the contracted
multi-indices `k`, of `a[i ++ k] * b[k ++ j]`, accumulated from `0`. -/
theorem getElem_tensordotCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat)
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) {i j : List Nat} (hi : InBounds i (tdFree1 a n))
    (hj : InBounds j (tdFree2 b n)) (hij : InBounds (i ++ j) (tensordotCore a b n h).shape) :
    (tensordotCore a b n h)[i ++ j] =
      Fin.foldl (Shape.size (tdContracted b n)) (fun acc t =>
        acc + a[i ++ unflattenIndex (tdContracted b n) t]'(inBounds_tdLeftIndex h hi t.isLt) *
          b[unflattenIndex (tdContracted b n) t ++ j]'(inBounds_tdRightIndex hj t.isLt)) 0 := by
  have hI := flatIndex_lt hi
  have hJ := flatIndex_lt hj
  refine (getElem_reshape (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _
    (shape_tdLeft a b n h) (shape_tdRight b n) (broadcastShapes_self [])) (tdFree1 a n ++ tdFree2 b n)
    _ (i ++ j) hij).trans ?_
  have hidx : unflattenIndex (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _
      (shape_tdLeft a b n h) (shape_tdRight b n) (broadcastShapes_self [])).shape
      (flatIndex (tdFree1 a n ++ tdFree2 b n) (i ++ j)) = [flatIndex (tdFree1 a n) i, flatIndex (tdFree2 b n) j] := by
    rw [shape_matmulCore, flatIndex_append hi.length_eq, List.nil_append]
    exact unflattenIndex_pair hJ
  rw [getElem_congr hidx]
  rw [getElem_matmulCore_matrix]
  congr 1
  funext acc t
  congr 2
  · unfold tdLeft
    rw [getElem_reshape]
    apply getElem_congr
    simp only [flatIndex_cons_cons, size_cons, size_nil, Nat.mul_one, flatIndex_nil_left,
      Nat.add_zero]
    conv => lhs; rw [tdShape_left a b n h]
    rw [unflattenIndex_append hI t.isLt, unflattenIndex_flatIndex hi]
  · unfold tdRight
    rw [getElem_reshape]
    apply getElem_congr
    simp only [flatIndex_cons_cons, size_cons, size_nil, Nat.mul_one, flatIndex_nil_left,
      Nat.add_zero]
    conv => lhs; rw [tdShape_right b n]
    rw [unflattenIndex_append t.isLt hJ, unflattenIndex_flatIndex hj]

/-- `matmul` is `matmul?` when the shapes fit. -/
theorem matmul_eq_of_matmul? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.matmul? b = some c) : a.matmul b = c := by
  unfold matmul
  rw [h]

/-- `tensordot` is `tensordot?` when the axes fit. -/
theorem tensordot_eq_of_tensordot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {n : Nat}
    (h : a.tensordot? b n = some c) : a.tensordot b n = c := by
  unfold tensordot
  rw [h]

end NDArray

end Numeric
