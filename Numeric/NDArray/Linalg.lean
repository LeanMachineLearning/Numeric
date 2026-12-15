/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.NDArray.Manipulation

/-!
# Linear algebra

`matmul` follows the array API standard:

* two arrays with at least two axes are stacks of matrices; their leading (batch) axes broadcast
  together and the last two axes are multiplied as matrices;
* a 1-dimensional first argument is treated as a row vector, and a 1-dimensional second argument as
  a column vector; the corresponding axis is removed from the result.

Each entry of a product is the sum `a[…, i, 0] * b[…, 0, l] + ⋯ + a[…, i, n-1] * b[…, n-1, l]`,
accumulated from `0` from left to right (`getElem_matmulCore`). NumericTheory identifies it with
`Matrix.mul` over a semiring.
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

theorem broadcastsTo_append {A batch : Shape} (h : BroadcastsTo A batch) (s : Shape) :
    BroadcastsTo (A ++ s) (batch ++ s) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨by simp; lia, ?_⟩
  have e : (batch ++ s).length - (A ++ s).length = batch.length - A.length := by simp; lia
  rw [e, List.drop_append_of_le_length (by lia)]
  exact broadcastCompat_append hc (broadcastCompat_refl s)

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

theorem matmul_left_lt {X p n R k : Nat} (hR : R < X * p) (hk : k < n) : R * n + k < X * p * n := by
  have : (R + 1) * n ≤ X * p * n := Nat.mul_le_mul_right _ hR
  rw [Nat.succ_mul] at this
  lia

theorem matmul_right_lt {X p n q R k l : Nat} (hR : R < X * p) (hk : k < n) (hl : l < q) :
    R / p * (n * q) + k * q + l < X * (n * q) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hR)
  have hB : R / p < X := (Nat.div_lt_iff_lt_mul hp).2 hR
  have h1 : (R / p + 1) * (n * q) ≤ X * (n * q) := Nat.mul_le_mul_right _ hB
  have h2 : (k + 1) * q ≤ n * q := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at h1 h2
  lia

/-- The product of two stacks of matrices: `a` of shape `A ++ [p, n]` and `b` of shape
`B ++ [n, q]`, whose batch shapes `A` and `B` broadcast to `batch`. Both factors are first broadcast to
contiguous stacks; each entry is then a dot product computed on the buffers. -/
@[specialize] def matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) : NDArray α :=
  let a' := a.broadcastTo (batch ++ [p, n])
    (ha ▸ broadcastsTo_append (broadcastsTo_of_broadcastShapes hbatch).1 _)
  let b' := b.broadcastTo (batch ++ [n, q])
    (hb ▸ broadcastsTo_append (broadcastsTo_of_broadcastShapes hbatch).2 _)
  { shape := batch ++ [p, q]
    buf := Storage.ofFn2 (Shape.size batch * p) q
      (fun R hR => (⟨(R * n, R / p * (n * q)), fun k hk l hl => by
          constructor
          · rw [a'.size_buf, shape_broadcastTo, size_append]
            simpa [Nat.mul_assoc] using matmul_left_lt hR hk
          · rw [b'.size_buf, shape_broadcastTo, size_append]
            simpa [Nat.mul_assoc] using matmul_right_lt hR hk hl⟩ :
        {r : Nat × Nat // ∀ k < n, ∀ l < q,
          r.1 + k < Storage.size a'.buf ∧ r.2 + k * q + l < Storage.size b'.buf}))
      (fun r l hl => Fin.foldl n (fun acc k =>
        acc + Storage.get a'.buf (r.val.1 + k) (r.property k k.isLt l hl).1 *
          Storage.get b'.buf (r.val.2 + k * q + l) (r.property k k.isLt l hl).2) 0)
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_append]
      simp [Nat.mul_assoc] }

@[simp] theorem shape_matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) :
    (matmulCore a b A B batch p n q ha hb hbatch).shape = batch ++ [p, q] := rfl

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
        acc + a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch hJ k.2) *
          b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch hJ k.2)) 0 := by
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

/-- Splits a shape with at least two axes into its batch shape and its last two axes. -/
def splitLast2? : Shape → Option (Shape × Nat × Nat)
  | [p, n] => some ([], p, n)
  | x :: y :: z :: rest => (splitLast2? (y :: z :: rest)).map fun (A, p, n) => (x :: A, p, n)
  | _ => none

theorem eq_of_splitLast2? : {s A : Shape} → {p n : Nat} → splitLast2? s = some (A, p, n) →
    s = A ++ [p, n]
  | [_, _], _, _, _, h => by simp [splitLast2?] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | x :: y :: z :: rest, A, p, n, h => by
    simp only [splitLast2?, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨A', p', n', h', hA⟩ := h
    simp only [Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl, rfl⟩ := hA
    rw [eq_of_splitLast2? h']
    rfl
  | [], _, _, _, h => by simp [splitLast2?] at h
  | [_], _, _, _, h => by simp [splitLast2?] at h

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

/-- `matmul` of two arrays with at least two axes each, or `none` if the shapes do not fit. -/
def matmulND? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  match ha : splitLast2? a.shape, hb : splitLast2? b.shape with
  | some (A, p, n), some (B, n', q) =>
    if hn : n' = n then
      match hbatch : broadcastShapes A B with
      | some batch =>
        some (matmulCore a b A B batch p n q (eq_of_splitLast2? ha) (hn ▸ eq_of_splitLast2? hb) hbatch)
      | none => none
    else none
  | _, _ => none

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

/-- The array API's `matmul`, or `none` if the shapes do not fit. A 1-dimensional first argument is
a row vector and a 1-dimensional second argument is a column vector; the corresponding axis is then
removed from the result. -/
def matmul? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  match a.shape, b.shape with
  | [n], [n'] => do
    let c ← matmulND? (← a.reshape? [1, (n : Int)]) (← b.reshape? [(n' : Int), 1])
    c.reshape? []
  | [n], _ => do
    let c ← matmulND? (← a.reshape? [1, (n : Int)]) b
    c.reshape? ((c.shape.eraseIdx (c.ndim - 2)).map Int.ofNat)
  | _, [n'] => do
    let c ← matmulND? a (← b.reshape? [(n' : Int), 1])
    c.reshape? (c.shape.dropLast.map Int.ofNat)
  | _, _ => matmulND? a b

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

/-- The array API's `matmul`. Panics if the shapes do not fit. -/
def matmul [Add α] [Mul α] [Zero α] (a b : NDArray α) : NDArray α :=
  match a.matmul? b with
  | some c => c
  | none => panic! s!"matmul: shapes {a.shape} and {b.shape} do not fit"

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

/-- The shape of the free axes of the first factor of `tensordot`. -/
def tdFree1 (a : NDArray α) (n : Nat) : Shape := a.shape.take (a.ndim - n)

/-- The contracted shape of `tensordot`. -/
def tdContracted (b : NDArray α) (n : Nat) : Shape := b.shape.take n

/-- The shape of the free axes of the second factor of `tensordot`. -/
def tdFree2 (b : NDArray α) (n : Nat) : Shape := b.shape.drop n

theorem tdShape_left (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    a.shape = tdFree1 a n ++ tdContracted b n := by
  rw [tdFree1, tdContracted, ← h, List.take_append_drop]

theorem tdShape_right (b : NDArray α) (n : Nat) : b.shape = tdContracted b n ++ tdFree2 b n :=
  (List.take_append_drop n b.shape).symm

/-- The first factor of `tensordot`, as a matrix: free coordinates by contracted coordinates. -/
def tdLeft (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    NDArray α :=
  a.reshape [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)]
    (by rw [tdShape_left a b n h, size_append]; simp)

/-- The second factor of `tensordot`, as a matrix: contracted coordinates by free coordinates. -/
def tdRight (b : NDArray α) (n : Nat) : NDArray α :=
  b.reshape [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)]
    (by rw [tdShape_right b n, size_append]; simp)

theorem shape_tdLeft (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    (tdLeft a b n h).shape = [] ++ [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)] := rfl

theorem shape_tdRight (b : NDArray α) (n : Nat) :
    (tdRight b n).shape = [] ++ [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)] := rfl

/-- `tensordot` when the contracted axes fit: a matrix product of the reshaped factors. -/
def tensordotCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat)
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) : NDArray α :=
  (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _ (shape_tdLeft a b n h)
    (shape_tdRight b n) (broadcastShapes_self [])).reshape (tdFree1 a n ++ tdFree2 b n)
    (by rw [shape_matmulCore, size_append]; simp)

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

/-- `tensordot a b n`: contracts the last `n` axes of `a` with the first `n` axes of `b`, which must
have the same lengths. The entry at `i ++ j` (free coordinates of `a`, then of `b`) is the sum of
`a[i ++ k] * b[k ++ j]` over the contracted multi-indices `k`, in row-major order, accumulated from
`0` (`getElem_tensordot`). It runs as a matrix product. Returns `none` if the axes do not fit. -/
def tensordot? [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat) : Option (NDArray α) :=
  if h : a.shape.drop (a.ndim - n) = b.shape.take n then
    some (tensordotCore a b n h)
  else none

/-- The array API's `tensordot` with an integer `axes`. Panics if the axes do not fit. -/
def tensordot [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat := 2) : NDArray α :=
  match a.tensordot? b n with
  | some c => c
  | none => panic! s!"tensordot: shapes {a.shape} and {b.shape} do not fit for {n} axes"

/-- The array API's `vecdot` for real entries: the sum of the products of the entries of `a` and `b`
along `axis` (the last one by default), whose lengths must agree, the other axes broadcasting
together. It runs as a batched matrix product of rows by columns. -/
def vecdot? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axis : Int := -1) : Option (NDArray α) :=
  match normalizeAxis a.ndim axis, normalizeAxis b.ndim axis with
  | some ka, some kb =>
    -- Move the contracted axis to the end, as a row of `a` and a column of `b`.
    match a.moveaxis? ka (a.ndim - 1), b.moveaxis? kb (b.ndim - 1) with
    | some a', some b' =>
      match a'.expandDims? (a'.ndim - 1), b'.expandDims? b'.ndim with
      | some a'', some b'' =>
        match a''.matmulND? b'' with
        -- Remove the two axes of length one of the product.
        | some c => c.reshape? ((c.shape.take (c.ndim - 2)).map Int.ofNat)
        | none => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

end NDArray

end Numeric
