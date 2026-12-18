/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg.Defs
public import Numeric.NDArray.Linalg.Impl
public import Numeric.Properties.NDArray.Linalg.Impl
public import Numeric.NDArray.Manipulation
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Linalg.Impl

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

`matmulCore` is a specification, with each entry an `Fin.foldl` sum, reading the factors at
`matmulLeftIndex` and `matmulRightIndex` (`Numeric.NDArray.Linalg.Defs`). Its code `matmulCoreImpl`
(`Numeric.NDArray.Linalg.Impl`), which the `@[csimp]` theorem `matmulCore_eq_matmulCoreImpl`
substitutes in compiled code, runs the kernel `Storage.matmulBuf` (`Numeric.Storage.Matmul`): it
reads the matrices of each batch at their offsets in the buffers of the factors, without
materializing the broadcast, and computes four entries of a row at once, each entry with the
additions of its own sum in the order of the specification. The theorem `matmulCore_eq_matmulCoreImpl`
follows from `getElem_matmulCoreImpl` (`Numeric.Properties.NDArray.Linalg.Impl`). All products
(`matmul`, `tensordot`, `vecdot`) run through `matmulCore`.

`freeAxes` and `tdAxes?` are the axes of `tensordot` with lists of axes, whose specification
`tensordotAxes?` and code `tensordotAxesImpl?` are in `Numeric.NDArray.Contraction` and
`Numeric.NDArray.Contraction.Impl`, with those of `vecdotCore?`.

`conjugate` is the specification `a.mapSame Conjugate.conj`; its code `conjugateImpl`
(`Numeric.NDArray.Linalg.Impl`) returns `a` itself on a real type (`conjugate_eq_conjugateImpl`).

The wrappers `matmul?`, `matmulND?`, `tensordot?`, … are compositions of these specifications. They
are exposed, so that the kernel evaluates them (`NumericTests/DecideLinalg.lean`).
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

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
@[expose] def matmulND? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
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
@[expose] def matmul? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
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
@[expose] def matmul [Add α] [Mul α] [Zero α] (a b : NDArray α) : NDArray α :=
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
@[expose] def tdLeft (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    NDArray α :=
  a.reshape [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)]
    (by rw [tdShape_left a b n h, size_append]; simp)

/-- The second factor of `tensordot`, as a matrix: contracted coordinates by free coordinates. -/
@[expose] def tdRight (b : NDArray α) (n : Nat) : NDArray α :=
  b.reshape [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)]
    (by rw [tdShape_right b n, size_append]; simp)

theorem shape_tdLeft (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    (tdLeft a b n h).shape = [] ++ [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)] := by rfl

theorem shape_tdRight (b : NDArray α) (n : Nat) :
    (tdRight b n).shape = [] ++ [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)] := by rfl

/-- `tensordot` when the contracted axes fit: a matrix product of the reshaped factors. -/
@[expose] def tensordotCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat)
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) : NDArray α :=
  (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _ (shape_tdLeft a b n h)
    (shape_tdRight b n) (broadcastShapes_self [])).reshape (tdFree1 a n ++ tdFree2 b n)
    (by rw [shape_matmulCore, size_append]; simp)

/-- `tensordot a b n`: contracts the last `n` axes of `a` with the first `n` axes of `b`, which must
have the same lengths. The entry at `i ++ j` (free coordinates of `a`, then of `b`) is the sum of
`a[i ++ k] * b[k ++ j]` over the contracted multi-indices `k`, in row-major order, accumulated from
`0` (`getElem_tensordot`). It runs as a matrix product. Returns `none` if the axes do not fit. -/
@[expose] def tensordot? [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat) :
    Option (NDArray α) :=
  if h : a.shape.drop (a.ndim - n) = b.shape.take n then
    some (tensordotCore a b n h)
  else none

/-- The array API's `tensordot` with an integer `axes`. Panics if the axes do not fit. -/
@[expose] def tensordot [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat := 2) : NDArray α :=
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

/-- The conjugates of the entries of `a`, as NumPy's `conj`.

This is the specification; the code is `conjugateImpl` (`conjugate_eq_conjugateImpl`), which returns
`a` itself on a real type. -/
@[expose] noncomputable def conjugate [Conjugate α] (a : NDArray α) : NDArray α :=
  a.mapSame Conjugate.conj

/-- The code of `conjugate` computes `conjugate`. -/
@[csimp] theorem conjugate_eq_conjugateImpl : @conjugate = @conjugateImpl := by
  funext α _ _ a
  unfold conjugate conjugateImpl
  split
  · rename_i h
    apply NDArray.ext (shape_mapSame _ _)
    intro i _ _
    rw [getElem_mapSame, Conjugate.conj_of_isReal h]
    rfl
  · rfl

end NDArray

end Numeric
