/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.NDArray.Manipulation
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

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

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The multi-index of the first factor of a batched matrix product, for the output multi-index
`J`: batch coordinates broadcast to the batch shape `A`, row `i`, column `k`. -/
@[expose] def matmulLeftIndex (A batch : Shape) (J : List Nat) (k : Nat) : List Nat :=
  broadcastIndex A (J.take batch.length) ++ [(J.drop batch.length).getD 0 0, k]

/-- The multi-index of the second factor of a batched matrix product, for the output multi-index
`J`: batch coordinates broadcast to the batch shape `B`, row `k`, column `l`. -/
@[expose] def matmulRightIndex (B batch : Shape) (J : List Nat) (k : Nat) : List Nat :=
  broadcastIndex B (J.take batch.length) ++ [k, (J.drop batch.length).getD 1 0]

theorem broadcastsTo_append {A batch : Shape} (h : BroadcastsTo A batch) (s : Shape) :
    BroadcastsTo (A ++ s) (batch ++ s) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨by simp; lia, ?_⟩
  have e : (batch ++ s).length - (A ++ s).length = batch.length - A.length := by simp; lia
  rw [e, List.drop_append_of_le_length (by lia)]
  exact broadcastCompat_append hc (broadcastCompat_refl s)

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
    (matmulCore a b A B batch p n q ha hb hbatch).shape = batch ++ [p, q] := by rfl

/-- Splits a shape with at least two axes into its batch shape and its last two axes. -/
@[expose] def splitLast2? : Shape → Option (Shape × Nat × Nat)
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

/-- The array API's `matmul`. Panics if the shapes do not fit. -/
def matmul [Add α] [Mul α] [Zero α] (a b : NDArray α) : NDArray α :=
  match a.matmul? b with
  | some c => c
  | none => panic! s!"matmul: shapes {a.shape} and {b.shape} do not fit"

/-- The shape of the free axes of the first factor of `tensordot`. -/
@[expose] def tdFree1 (a : NDArray α) (n : Nat) : Shape := a.shape.take (a.ndim - n)

/-- The contracted shape of `tensordot`. -/
@[expose] def tdContracted (b : NDArray α) (n : Nat) : Shape := b.shape.take n

/-- The shape of the free axes of the second factor of `tensordot`. -/
@[expose] def tdFree2 (b : NDArray α) (n : Nat) : Shape := b.shape.drop n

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
    (tdLeft a b n h).shape = [] ++ [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)] := by rfl

theorem shape_tdRight (b : NDArray α) (n : Nat) :
    (tdRight b n).shape = [] ++ [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)] := by rfl

/-- `tensordot` when the contracted axes fit: a matrix product of the reshaped factors. -/
def tensordotCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat)
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) : NDArray α :=
  (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _ (shape_tdLeft a b n h)
    (shape_tdRight b n) (broadcastShapes_self [])).reshape (tdFree1 a n ++ tdFree2 b n)
    (by rw [shape_matmulCore, size_append]; simp)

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
