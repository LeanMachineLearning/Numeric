/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Storage.Matmul
public import Numeric.Properties.Storage.Matmul
public import Numeric.NDArray.Broadcast
public import Numeric.Complex
public import Numeric.Properties.NDArray.Broadcast

/-!
# The code of the matrix products and of the conjugation

`matmulCoreImpl` and `conjugateImpl` compute `NDArray.matmulCore` and `NDArray.conjugate`
(`Numeric.NDArray.Linalg`, where the `@[csimp]` theorems `matmulCore_eq_matmulCoreImpl` and
`conjugate_eq_conjugateImpl` substitute them).

* `matmulCoreImpl` runs the kernel `Storage.matmulBuf` (`Numeric.Storage.Matmul`): it reads the
  matrices of each batch at their offsets in the buffers of the factors (`batchPosFast`), without
  materializing the broadcast, and computes four entries of a row at once, each entry with the
  additions of its own sum in the order of the specification.
* `conjugateImpl` returns `a` itself on a real type.

The theorem giving the entries of `matmulCoreImpl` is in `Numeric.Properties.NDArray.Linalg.Impl`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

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

/-- `conjugate`, without copying `a` on a real type, whose conjugation is the identity. -/
def conjugateImpl [Conjugate α] (a : NDArray α) : NDArray α :=
  if Conjugate.isReal α then a else a.mapSame Conjugate.conj

end NDArray

end Numeric
