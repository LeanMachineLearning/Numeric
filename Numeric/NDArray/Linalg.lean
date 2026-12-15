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

/-- The product of two stacks of matrices: `a` of shape `A ++ [p, n]` and `b` of shape
`B ++ [n, q]`, whose batch shapes `A` and `B` broadcast to `batch`. -/
@[specialize] def matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) : NDArray α :=
  ofFn (batch ++ [p, q]) fun J hJ =>
    Fin.foldl n (fun acc k =>
      acc + a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch hJ k.2) *
        b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch hJ k.2)) 0

@[simp] theorem shape_matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) :
    (matmulCore a b A B batch p n q ha hb hbatch).shape = batch ++ [p, q] := rfl

theorem getElem_matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) (J : List Nat)
    (hJ : InBounds J (matmulCore a b A B batch p n q ha hb hbatch).shape) :
    (matmulCore a b A B batch p n q ha hb hbatch)[J] =
      Fin.foldl n (fun acc k =>
        acc + a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch hJ k.2) *
          b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch hJ k.2)) 0 := by
  simp [matmulCore]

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

end NDArray

end Numeric
