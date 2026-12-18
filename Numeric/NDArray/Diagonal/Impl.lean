/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Diagonal.Defs
public import Numeric.ForLean.Nat
public import Numeric.AnyReduce
public import Numeric.NDArray.Search
public import Numeric.Properties.NDArray.Manipulation
import Numeric.Properties.NDArray.Search
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search

/-!
# The code of the diagonals, outer products and `argwhere`

The twins of the specifications of `Numeric.NDArray.Diagonal`, which the `@[csimp]` theorems there
substitute in compiled code. They read the buffers directly: `diagLastImpl` one row of the diagonal
after the other, `diagMatrixAuxImpl` and `outerWithImpl` build their buffers row by row, and
`argwhereByImpl` converts the positions of the selected entries to multi-indices with the strides
computed once. `diagonalImpl?` reads a diagonal of the last two axes directly (`diagLastImpl`), and
moves the two axes to the end otherwise (`diagPerm`).
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The code of `diagLast`: the entries are read from the buffer of `b`, one row of the diagonal
after the other. -/
def diagLastImpl (b : NDArray α) (P : Shape) (n1 n2 : Nat) (hs : b.shape = P ++ [n1, n2])
    (offset : Int) : NDArray α :=
  ⟨P ++ [diagLength n1 n2 offset],
    Storage.ofFn2 (Shape.size P) (diagLength n1 n2 offset) (fun q hq => (⟨q, hq⟩ : Fin (Shape.size P)))
      (fun q l hl =>
        Storage.get b.buf ((q.1 * n1 + (l + (diagStart offset).1)) * n2 + (l + (diagStart offset).2))
          (by
            have h := lt_of_lt_diagLength hl
            rw [b.size_buf, hs, size_append, size_cons, size_cons, size_nil, Nat.mul_one,
              ← Nat.mul_assoc]
            exact Nat.mul_add_lt_mul_of_lt_of_lt' (Nat.mul_add_lt_mul_of_lt_of_lt' q.2 h.1) h.2)),
    by rw [Storage.size_ofFn2', size_append, size_cons, size_nil, Nat.mul_one]⟩

/-- The code of `diagonal?`: when the two axes are the last two (as for a matrix), the diagonal is
read from `a` directly (`diagLast`); otherwise the two axes are first moved to the end
(`diagPerm`). -/
def diagonalImpl? (a : NDArray α) (offset : Int := 0) (axis1 : Int := 0) (axis2 : Int := 1) :
    Option (NDArray α) :=
  match h1 : normalizeAxis a.ndim axis1, h2 : normalizeAxis a.ndim axis2 with
  | some i, some j =>
    if hij : i = j then none
    else
      have hi := normalizeAxis_lt h1
      have hj := normalizeAxis_lt h2
      if hl : i + 2 = a.ndim ∧ j + 1 = a.ndim then
        have hj' : j = i + 1 := by lia
        some (a.diagLastImpl (a.shape.take i) (a.shape.getD i 0) (a.shape.getD j 0) (by
          rw [hj']; exact eq_take_append_getD_pair hl.1.symm) offset)
      else
        let b := a.permuteDims (diagPerm a.ndim i j) (isPermutation_diagPerm hi hj hij)
        some (b.diagLastImpl (b.shape.take (a.ndim - 2)) (a.shape.getD i 0) (a.shape.getD j 0) (by
          have hb : b.shape = permuteShape a.shape (diagPerm a.ndim i j) :=
            shape_permuteDims a _ _
          have hlen : b.shape.length = a.ndim := by
            rw [hb]; simp only [permuteShape, List.length_map]
            exact (isPermutation_diagPerm hi hj hij).length_eq
          have hfl : ((List.range a.ndim).filter (fun m => m != i && m != j)).length =
              a.ndim - 2 := by
            have := (isPermutation_diagPerm hi hj hij).length_eq
            simp only [diagPerm, List.length_append, List.length_cons, List.length_nil] at this
            lia
          conv => lhs; rw [← List.take_append_drop (a.ndim - 2) b.shape]
          congr 1
          rw [hb]
          simp only [permuteShape, diagPerm, List.map_append, List.drop_append, List.length_map,
            hfl, Nat.sub_self, List.drop_zero, List.map_cons, List.map_nil]
          rw [List.drop_eq_nil_of_le (by simp [hfl]), List.nil_append]) offset)
  | _, _ => none

/-- The code of `diagMatrixAux`: the buffer is built row by row, reading the buffer of `v`. -/
def diagMatrixAuxImpl [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n]) (r0 c0 : Nat)
    (h0 : r0 = 0 ∨ c0 = 0) : NDArray α :=
  ⟨[n + r0 + c0, n + r0 + c0],
    Storage.ofFn2 (n + r0 + c0) (n + r0 + c0) (fun r hr => (⟨r, hr⟩ : Fin (n + r0 + c0)))
      (fun r c hc =>
        if h : r0 ≤ r.1 ∧ c0 ≤ c ∧ r.1 - r0 = c - c0 then
          Storage.get v.buf (c - c0) (by
            rw [v.size_buf, hs, size_cons, size_nil, Nat.mul_one]
            have := r.2
            lia)
        else 0),
    by rw [Storage.size_ofFn2', size_cons, size_cons, size_nil, Nat.mul_one]⟩

/-- The code of `outerWith`: the buffer is built row by row. -/
@[specialize] def outerWithImpl {β : Type v} {γ : Type w} [Storage β] [Storage γ] (f : α → β → γ)
    (a : NDArray α) (b : NDArray β) : NDArray γ :=
  ⟨[a.shape.size, b.shape.size],
    Storage.ofFn2 a.shape.size b.shape.size
      (fun i hi => Storage.get a.buf i (by rw [a.size_buf]; exact hi))
      (fun x j hj => f x (Storage.get b.buf j (by rw [b.size_buf]; exact hj))),
    by rw [Storage.size_ofFn2']; simp [size_cons]⟩

/-- The code of `argwhereBy`: the positions of the selected entries are found in the buffer, then
each is converted to a multi-index with the strides computed once. -/
@[specialize] def argwhereByImpl (p : α → Bool) (a : NDArray α) : NDArray Nat :=
  let pos := Storage.positions p a.buf
  let strides := ((List.range a.ndim).map fun d => Shape.size (a.shape.drop (d + 1))).toArray
  let dims := a.shape.toArray
  ⟨[pos.size, a.ndim],
    Storage.ofFn2 pos.size a.ndim (fun r hr => pos[r])
      (fun k d _ => k / strides.getD d 1 % dims.getD d 0),
    by rw [Storage.size_ofFn2']; simp [size_cons]⟩

end NDArray

end Numeric
