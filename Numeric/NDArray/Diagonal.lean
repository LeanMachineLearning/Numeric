/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.AnyReduce
public import Numeric.NDArray.Search
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search

/-!
# Diagonals, traces, outer products and `argwhere`

* `diagonal?` is NumPy's `diagonal(a, offset, axis1, axis2)`: the entries `[…, y + r0, …, y + c0, …]`
  of `a` along the axes `axis1` and `axis2`, where `(r0, c0) = diagStart offset`, as the last axis of
  the result, the other axes keeping their order. When the two axes are the last two (as for a
  matrix), the diagonal is read from `a` directly (`diagLast`); otherwise the two axes are first
  moved to the end (`diagPerm`).
* `trace` sums the diagonal; `AnyNDArray.trace?` accumulates it in NumPy's data type, as `sum`.
* `diag?` is NumPy's `diag`: the matrix with a given diagonal, or the diagonal of a matrix.
* `outerWith f a b` is the matrix of `f x y` for the entries `x` of `a` and `y` of `b`, in row-major
  order; NumPy's `outer` is `outerWith (· * ·)`.
* `argwhereBy p a` lists the multi-indices of the entries for which `p` holds, as the rows of a
  matrix with `a.ndim` columns (NumPy's `argwhere`).
-/

public section

universe u v w

namespace Numeric

open Shape

/-! ### Diagonals -/

/-- The first entry of the diagonal at `offset`: row `r0`, column `c0`. -/
@[expose] def diagStart (offset : Int) : Nat × Nat :=
  if 0 ≤ offset then (0, offset.toNat) else ((-offset).toNat, 0)

/-- The number of entries of the diagonal at `offset` of an `n1 × n2` matrix. -/
@[expose] def diagLength (n1 n2 : Nat) (offset : Int) : Nat :=
  min (n1 - (diagStart offset).1) (n2 - (diagStart offset).2)

theorem diagStart_zero (offset : Int) : (diagStart offset).1 = 0 ∨ (diagStart offset).2 = 0 := by
  unfold diagStart; split <;> simp

theorem lt_of_lt_diagLength {n1 n2 : Nat} {offset : Int} {y : Nat}
    (hy : y < diagLength n1 n2 offset) :
    y + (diagStart offset).1 < n1 ∧ y + (diagStart offset).2 < n2 := by
  unfold diagLength at hy
  constructor <;> lia

/-- The permutation that moves the axes `i` and `j` to the end, the others keeping their order. -/
@[expose] def diagPerm (n i j : Nat) : List Nat :=
  (List.range n).filter (fun m => m != i && m != j) ++ [i, j]

theorem isPermutation_diagPerm {n i j : Nat} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    IsPermutation (diagPerm n i j) n := by
  have hnd : (diagPerm n i j).Nodup := by
    unfold diagPerm
    rw [List.nodup_append]
    refine ⟨List.nodup_range.filter _, by simp [hij], ?_⟩
    intro a ha b hb
    simp only [List.mem_filter, bne_iff_ne, Bool.and_eq_true] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ha.2.1
    · exact ha.2.2
  unfold IsPermutation
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro x
  simp only [diagPerm, List.mem_append, List.mem_filter, List.mem_range, bne_iff_ne,
    Bool.and_eq_true, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨hx, -⟩ | rfl | rfl) <;> assumption
  · intro hx
    by_cases h1 : x = i
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : x = j
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨hx, by simpa using h1, by simpa using h2⟩

theorem eq_take_append_getD_pair {s : Shape} {i : Nat} (hs : s.length = i + 2) :
    s = s.take i ++ [s.getD i 0, s.getD (i + 1) 0] := by
  apply List.ext_getElem (by simp [hs])
  intro k h1 h2
  rw [List.getElem_append]
  split
  · simp
  · rename_i hk
    simp only [List.length_take, hs, Nat.min_def, Nat.le_add_right, ↓reduceIte] at hk
    have hk' : k = i ∨ k = i + 1 := by lia
    have hm : min i s.length = i := by lia
    rcases hk' with rfl | rfl
    · simp [hm, List.getElem?_eq_getElem h1]
    · simp [hm, List.getElem?_eq_getElem h1]

theorem eq_singleton_of_length {s : Shape} (hs : s.length = 1) : s = [s.getD 0 0] := by
  match s, hs with
  | [x], _ => rfl

namespace NDArray

variable {α : Type u} [Storage α]

/-- The diagonal at `offset` of the last two axes of `b`, whose shape is `P ++ [n1, n2]`: the entry
at `jp ++ [y]` is the entry of `b` at `jp ++ [y + r0, y + c0]` (`getElem_diagLast`). -/
def diagLast (b : NDArray α) (P : Shape) (n1 n2 : Nat) (hs : b.shape = P ++ [n1, n2])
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

/-- NumPy's `diagonal(a, offset, axis1, axis2)`: the diagonal at `offset` of the axes `axis1` and
`axis2`, as the last axis, the other axes keeping their order. `none` where NumPy raises: fewer than
two axes, an axis out of range, or twice the same axis. -/
def diagonal? (a : NDArray α) (offset : Int := 0) (axis1 : Int := 0) (axis2 : Int := 1) :
    Option (NDArray α) :=
  match h1 : normalizeAxis a.ndim axis1, h2 : normalizeAxis a.ndim axis2 with
  | some i, some j =>
    if hij : i = j then none
    else
      have hi := normalizeAxis_lt h1
      have hj := normalizeAxis_lt h2
      if hl : i + 2 = a.ndim ∧ j + 1 = a.ndim then
        have hj' : j = i + 1 := by lia
        some (a.diagLast (a.shape.take i) (a.shape.getD i 0) (a.shape.getD j 0) (by
          rw [hj']; exact eq_take_append_getD_pair hl.1.symm) offset)
      else
        let b := a.permuteDims (diagPerm a.ndim i j) (isPermutation_diagPerm hi hj hij)
        some (b.diagLast (b.shape.take (a.ndim - 2)) (a.shape.getD i 0) (a.shape.getD j 0) (by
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

/-- NumPy's `diagonal`. Panics where NumPy raises. -/
def diagonal! (a : NDArray α) (offset : Int := 0) (axis1 : Int := 0) (axis2 : Int := 1) :
    NDArray α :=
  match a.diagonal? offset axis1 axis2 with
  | some r => r
  | none => panic! "diagonal: invalid axes"

/-- NumPy's `trace(a, offset, axis1, axis2)`: the sums of the diagonals, in the type of the entries
(see `AnyNDArray.trace?` for NumPy's accumulation type), each summed pairwise as by `sum` along the
last axis of `diagonal?`. NumPy sums in this order when no other axis of `a` comes after `axis1` and
`axis2` in memory, as for matrices; otherwise its iterator adds the diagonals one by one. -/
def trace? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) (offset : Int := 0) (axis1 : Int := 0)
    (axis2 : Int := 1) : Option (NDArray α) :=
  (a.diagonal? offset axis1 axis2).map fun d => d.sum (some [-1])

/-- The `m × m` matrix, `m = n + r0 + c0`, with the entries of `v` (of shape `[n]`) on the diagonal
starting at row `r0` and column `c0`, and `0` elsewhere. -/
def diagMatrixAux [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n]) (r0 c0 : Nat)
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

/-- The square matrix of size `n + |offset|` with the entries of `v` (of length `n`) on its diagonal
at `offset`, and `0` elsewhere. -/
def diagMatrix [Zero α] (v : NDArray α) (hv : v.ndim = 1) (offset : Int) : NDArray α :=
  v.diagMatrixAux (v.shape.getD 0 0) (eq_singleton_of_length hv) (diagStart offset).1
    (diagStart offset).2 (diagStart_zero offset)

/-- NumPy's `diag(v, k)`: for a 1-dimensional `v`, the square matrix with `v` on its diagonal at `k`
(`diagMatrix`); for a matrix, its diagonal at `k`. `none` for other numbers of axes. -/
def diag? [Zero α] (v : NDArray α) (k : Int := 0) : Option (NDArray α) :=
  if hv : v.ndim = 1 then some (v.diagMatrix hv k)
  else if v.ndim = 2 then v.diagonal? k
  else none

/-! ### Outer products -/

/-- The matrix of `f x y` for the entries `x` of `a` and `y` of `b` in row-major order: NumPy's
`outer` for `f = (· * ·)`. -/
@[specialize] def outerWith {β : Type v} {γ : Type w} [Storage β] [Storage γ] (f : α → β → γ)
    (a : NDArray α) (b : NDArray β) : NDArray γ :=
  ⟨[a.shape.size, b.shape.size],
    Storage.ofFn2 a.shape.size b.shape.size
      (fun i hi => Storage.get a.buf i (by rw [a.size_buf]; exact hi))
      (fun x j hj => f x (Storage.get b.buf j (by rw [b.size_buf]; exact hj))),
    by rw [Storage.size_ofFn2']; simp [size_cons]⟩

/-- NumPy's `outer(a, b)`. -/
@[specialize] def outer [Mul α] (a b : NDArray α) : NDArray α := outerWith (· * ·) a b

/-! ### `argwhere` -/

/-- The multi-indices of the entries of `a` for which `p` holds, in row-major order, as the rows of
a matrix with `a.ndim` columns (`getElem_argwhereBy`). -/
@[specialize] def argwhereBy (p : α → Bool) (a : NDArray α) : NDArray Nat :=
  let pos := Storage.positions p a.buf
  let strides := ((List.range a.ndim).map fun d => Shape.size (a.shape.drop (d + 1))).toArray
  let dims := a.shape.toArray
  ⟨[pos.size, a.ndim],
    Storage.ofFn2 pos.size a.ndim (fun r hr => pos[r])
      (fun k d _ => k / strides.getD d 1 % dims.getD d 0),
    by rw [Storage.size_ofFn2']; simp [size_cons]⟩

/-- NumPy's `argwhere(a)`: the multi-indices of the nonzero entries, as rows. -/
@[specialize] def argwhere [Truthy α] (a : NDArray α) : NDArray Nat := argwhereBy Truthy.isNonzero a

end NDArray

namespace AnyNDArray

/-- NumPy's `diagonal`, on an array of any data type. -/
def diagonal? (a : AnyNDArray) (offset : Int := 0) (axis1 : Int := 0) (axis2 : Int := 1) :
    Except String AnyNDArray :=
  match a.arr.diagonal? offset axis1 axis2 with
  | some d => .ok ⟨a.dtype, d⟩
  | none => .error s!"diagonal: invalid axes {axis1} and {axis2} for an array with {a.arr.ndim} axes"

/-- NumPy's `trace(a, offset, axis1, axis2, dtype)`: the sums of the diagonals, accumulated in the
data type `dtype`, by default `a.dtype.sumType`, as by `sum?`. -/
def trace? (a : AnyNDArray) (offset : Int := 0) (axis1 : Int := 0) (axis2 : Int := 1)
    (dtype : Option DType := none) : Except String AnyNDArray := do
  let d ← a.diagonal? offset axis1 axis2
  d.sum? (some [-1]) false dtype

end AnyNDArray

end Numeric
