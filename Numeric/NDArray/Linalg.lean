/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Storage.Matmul
public import Numeric.Spec.Storage.Matmul
public import Numeric.NDArray.Broadcast
public import Numeric.Complex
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

## Implementation

`matmulCore` is a specification, with each entry an `Fin.foldl` sum. Its code `matmulCoreImpl`,
which the `@[csimp]` theorem `matmulCore_eq_matmulCoreImpl` substitutes in compiled code, runs the
kernel `Storage.matmulBuf` (`Numeric.Storage.Matmul`): it reads the matrices of each batch at their
offsets in the buffers of the factors, without materializing the broadcast, and computes four entries
of a row at once, each entry with the additions of its own sum in the order of the specification.
All products (`matmul`, `tensordot`, `vecdot`) run through `matmulCore`.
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

/-- The position, in a stack of matrices of batch shape `A`, of the matrix used by the batch `β` of
the broadcast batch shape `batch` (both in row-major order). -/
@[expose] def batchPos (A batch : Shape) (β : Nat) : Nat :=
  flatIndex A (broadcastIndex A (unflattenIndex batch β))

theorem batchPos_lt {A batch : Shape} (h : BroadcastsTo A batch) {β : Nat} (hβ : β < batch.size) :
    batchPos A batch β < A.size :=
  flatIndex_lt (inBounds_broadcastIndex h (inBounds_unflattenIndex hβ))

/-- `batchPos A batch β`, computed without lists when `A` is `batch` (`same`) or holds a single
matrix (`single`), as `batchPosFast_eq` states. -/
@[expose] def batchPosFast (same single : Bool) (A batch : Shape) (β : Nat) : Nat :=
  if same then β else if single then 0 else batchPos A batch β

theorem batchPosFast_eq {A batch : Shape} (h : BroadcastsTo A batch) {β : Nat}
    (hβ : β < batch.size) :
    batchPosFast (A == batch) (A.size == 1) A batch β = batchPos A batch β := by
  unfold batchPosFast
  split
  · rename_i hs
    simp only [beq_iff_eq] at hs
    subst hs
    unfold batchPos
    rw [broadcastIndex_self (inBounds_unflattenIndex hβ), flatIndex_unflattenIndex hβ]
  · split
    · rename_i hs
      have := batchPos_lt h hβ
      simp only [beq_iff_eq] at hs
      lia
    · rfl

/-- The offsets of the matrices of the batch `β` in the buffers of the factors of `matmulCore`
fit. -/
theorem matmulFits_batchPos (a b : NDArray α) {A B batch : Shape} {p n q : Nat}
    (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) {β : Nat} (hβ : β < batch.size) :
    Storage.MatmulFits a.buf b.buf p n q
      (batchPos A batch β * (p * n), batchPos B batch β * (n * q)) := by
  have hA := batchPos_lt (broadcastsTo_of_broadcastShapes hbatch).1 hβ
  have hB := batchPos_lt (broadcastsTo_of_broadcastShapes hbatch).2 hβ
  refine ⟨fun i hi k hk => ?_, fun k hk l hl => ?_⟩
  · rw [a.size_buf, ha, size_append, Nat.add_assoc]
    simpa using Nat.mul_add_lt_mul_of_lt_of_lt' hA (Nat.mul_add_lt_mul_of_lt_of_lt' hi hk)
  · rw [b.size_buf, hb, size_append, Nat.add_assoc]
    simpa using Nat.mul_add_lt_mul_of_lt_of_lt' hB (Nat.mul_add_lt_mul_of_lt_of_lt' hk hl)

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

/-- The product of two stacks of matrices: `a` of shape `A ++ [p, n]` and `b` of shape
`B ++ [n, q]`, whose batch shapes `A` and `B` broadcast to `batch`. The entry at `J` (batch
coordinates, row `i`, column `l`) is `a[…, i, 0] * b[…, 0, l] + ⋯ + a[…, i, n-1] * b[…, n-1, l]`,
accumulated from `0` from left to right, the batch coordinates of each factor broadcast from those
of `J` (`matmulLeftIndex`, `matmulRightIndex`).

This is the specification; the code is `matmulCoreImpl` (`matmulCore_eq_matmulCoreImpl`). -/
@[expose] noncomputable def matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α)
    (A B batch : Shape) (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) : NDArray α :=
  ofFn (batch ++ [p, q]) fun J hJ => Fin.foldl n (fun acc k =>
    acc + a[matmulLeftIndex A batch J k]'(ha ▸ inBounds_matmulLeftIndex hbatch hJ k.2) *
      b[matmulRightIndex B batch J k]'(hb ▸ inBounds_matmulRightIndex hbatch hJ k.2)) 0

/-- `matmulCore` with the kernel `Storage.matmulBuf`, which reads the matrices of each batch in the
buffers of `a` and `b`, without materializing the broadcast. -/
@[specialize] def matmulCoreImpl [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) : NDArray α :=
  let sameA := A == batch
  let singleA := A.size == 1
  let sameB := B == batch
  let singleB := B.size == 1
  { shape := batch ++ [p, q]
    buf := Storage.matmulBuf a.buf b.buf batch.size p n q
      (fun β _ => (batchPosFast sameA singleA A batch β * (p * n),
        batchPosFast sameB singleB B batch β * (n * q)))
      (fun β hβ => by
        rw [batchPosFast_eq (broadcastsTo_of_broadcastShapes hbatch).1 hβ,
          batchPosFast_eq (broadcastsTo_of_broadcastShapes hbatch).2 hβ]
        exact matmulFits_batchPos a b ha hb hbatch hβ)
    size_buf := by
      rw [Storage.size_matmulBuf, size_append]
      simp }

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

/-- The code of `matmulCore` computes `matmulCore`. -/
@[csimp] theorem matmulCore_eq_matmulCoreImpl : @matmulCore = @matmulCoreImpl := by
  funext α _ _ _ _ a b A B batch p n q ha hb hbatch
  apply NDArray.ext (by rfl)
  intro J hJ _
  rw [getElem_matmulCoreImpl]
  simp only [matmulCore, getElem_ofFn]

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

/-! ### `tensordot` with lists of axes -/

/-- The axes among `0, …, n - 1` that are not in `axes`, in increasing order: the free axes of a
factor of `tensordot`. -/
@[expose] def freeAxes (n : Nat) (axes : List Nat) : List Nat := (List.range n).filter (· ∉ axes)

/-- The contracted axes of a factor of `tensordot` with `ndim` axes, given as in NumPy, possibly
negative: `none` if an axis is out of range or if two of them are the same axis. -/
@[expose] def tdAxes? (ndim : Nat) (axes : List Int) : Option (List Nat) :=
  match axes.mapM (normalizeAxis ndim) with
  | some ax => if ax.Nodup then some ax else none
  | none => none

/-- `a.permuteDims? p`, without copying `a` when `p` is the identity. -/
def permuteDimsCopy? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if p = List.range a.ndim then some a else a.permuteDims? p

/-- NumPy's `tensordot(a, b, axes=(axesA, axesB))`: contracts the axes `axesA` of `a` with the axes
`axesB` of `b`, pairwise, which must have the same lengths. The axes may be negative, counted from
the end. The result has the free axes of `a`, then those of `b`, in their order. Its entry at
`i ++ j` is the sum of the products `a[…] * b[…]` over the multi-indices `k` of the contracted axes,
taken in the order of `axesA` (and `axesB`), in row-major order, accumulated from `0`
(`getElem_tensordotAxes?`).

As NumPy, it moves the contracted axes of `a` to the end and those of `b` to the front
(`permuteDims`, skipped when the axes are already in place), then multiplies the matrices of the
reshaped arrays (`tensordot?`, `matmulCore`). Returns `none`, where NumPy raises, if `axesA` and
`axesB` have different lengths, if an axis is out of range, if an axis appears twice in a list (also
as a negative and a nonnegative axis), or if the lengths of paired axes differ. -/
def tensordotAxes? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    Option (NDArray α) :=
  match tdAxes? a.ndim axesA, tdAxes? b.ndim axesB with
  | some ax, some bx =>
    if ax.length = bx.length then
      match a.permuteDimsCopy? (freeAxes a.ndim ax ++ ax),
        b.permuteDimsCopy? (bx ++ freeAxes b.ndim bx) with
      | some a', some b' => a'.tensordot? b' ax.length
      | _, _ => none
    else none
  | _, _ => none

/-- NumPy's `tensordot` with lists of axes, as `tensordotAxes?`. Panics if the axes do not fit. -/
def tensordotAxes! [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    NDArray α :=
  match a.tensordotAxes? b axesA axesB with
  | some c => c
  | none => panic! s!"tensordot: axes {axesA} and {axesB} do not fit the shapes {a.shape} and {b.shape}"

/-- Moves the axis `k` of `a` to the end, as `moveaxis?`, without copying `a` when `k` is already
its last axis. -/
def moveaxisLast? (a : NDArray α) (k : Nat) : Option (NDArray α) :=
  if k + 1 = a.ndim then some a else a.moveaxis? k (a.ndim - 1)

/-- The conjugates of the entries of `a`, as NumPy's `conj`: `a` itself on a real type. -/
def conjugate [Conjugate α] (a : NDArray α) : NDArray α :=
  if Conjugate.isReal α then a else a.mapSame Conjugate.conj

/-- `vecdot` without the conjugation: the sum of the products of the entries of `a` and `b` along
`axis` (the last one by default), whose lengths must agree, the other axes broadcasting together.
It runs as a batched matrix product of rows by columns. -/
def vecdotCore? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axis : Int := -1) :
    Option (NDArray α) :=
  match normalizeAxis a.ndim axis, normalizeAxis b.ndim axis with
  | some ka, some kb =>
    -- Move the contracted axis to the end, as a row of `a` and a column of `b`.
    match a.moveaxisLast? ka, b.moveaxisLast? kb with
    | some a', some b' =>
      if b'.ndim = 1 then
        -- A single vector `b`: the product of the matrix of the rows of `a` by the column `b`.
        let rows : Shape := a'.shape.dropLast
        match a'.reshape? [(rows.size : Int), (a'.shape.getLastD 0 : Int)],
          b'.reshape? [(b'.shape.getLastD 0 : Int), 1] with
        | some a'', some b'' =>
          match a''.matmulND? b'' with
          | some c => c.reshape? (rows.map Int.ofNat)
          | none => none
        | _, _ => none
      else
      -- Insert the axes of length one by reshaping, which does not copy the entries.
      match a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat),
        b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) with
      | some a'', some b'' =>
        match a''.matmulND? b'' with
        -- Remove the two axes of length one of the product.
        | some c => c.reshape? ((c.shape.take (c.ndim - 2)).map Int.ofNat)
        | none => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- The array API's `vecdot`, as NumPy's: the sum of the products of the conjugates of the entries
of `a` with the entries of `b` along `axis` (the last one by default), whose lengths must agree, the
other axes broadcasting together. On real entries the conjugation does nothing. -/
def vecdot? [Add α] [Mul α] [Zero α] [Conjugate α] (a b : NDArray α) (axis : Int := -1) :
    Option (NDArray α) :=
  vecdotCore? a.conjugate b axis

end NDArray

end Numeric
