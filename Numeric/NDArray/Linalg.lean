import Numeric.NDArray.Broadcast
import Numeric.NDArray.Manipulation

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

/-- The array API's `matmul`, or `none` if the shapes do not fit. -/
def matmul? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  -- Promote 1-dimensional arguments to matrices.
  let a' : Option (NDArray α) := match a.shape with
    | [n] => a.reshape? [1, (n : Int)]
    | _ => some a
  let b' : Option (NDArray α) := match b.shape with
    | [n] => b.reshape? [(n : Int), 1]
    | _ => some b
  match a', b' with
  | some a', some b' =>
    if ha2 : 2 ≤ a'.ndim ∧ 2 ≤ b'.ndim then
      let A := a'.shape.take (a'.ndim - 2)
      let B := b'.shape.take (b'.ndim - 2)
      let p := a'.shape.getD (a'.ndim - 2) 0
      let n := a'.shape.getD (a'.ndim - 1) 0
      let n' := b'.shape.getD (b'.ndim - 2) 0
      let q := b'.shape.getD (b'.ndim - 1) 0
      if hn : n = n' then
        match hbatch : broadcastShapes A B with
        | none => none
        | some batch =>
          have ha : a'.shape = A ++ [p, n] := eq_take_append_pair a'.shape ha2.1
          have hb : b'.shape = B ++ [n, q] := by
            rw [hn]; exact eq_take_append_pair b'.shape ha2.2
          let c := matmulCore a' b' A B batch p n q ha hb hbatch
          -- Remove the axes added by the promotion.
          match a.shape, b.shape with
          | [_], [_] => c.reshape? []
          | [_], _ => c.reshape? ((batch ++ [q]).map Int.ofNat)
          | _, [_] => c.reshape? ((batch ++ [p]).map Int.ofNat)
          | _, _ => some c
      else none
    else none
  | _, _ => none

/-- The array API's `matmul`. Panics if the shapes do not fit. -/
def matmul [Add α] [Mul α] [Zero α] (a b : NDArray α) : NDArray α :=
  match a.matmul? b with
  | some c => c
  | none => panic! s!"matmul: shapes {a.shape} and {b.shape} do not fit"

end NDArray

end Numeric
