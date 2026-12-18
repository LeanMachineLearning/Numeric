/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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
public import Numeric.NDArray.Diagonal.Impl
import all Numeric.NDArray.Diagonal.Impl
import Numeric.Properties.NDArray.Diagonal.Impl

/-!
# Diagonals, traces, outer products and `argwhere`

* `diagonal?` is NumPy's `diagonal(a, offset, axis1, axis2)`: the entries `[…, y + r0, …, y + c0, …]`
  of `a` along the axes `axis1` and `axis2`, where `(r0, c0) = diagStart offset`, as the last axis of
  the result, the other axes keeping their order.
* `trace` sums the diagonal; `AnyNDArray.trace?` accumulates it in NumPy's data type, as `sum`.
* `diag?` is NumPy's `diag`: the matrix with a given diagonal, or the diagonal of a matrix.
* `outerWith f a b` is the matrix of `f x y` for the entries `x` of `a` and `y` of `b`, in row-major
  order; NumPy's `outer` is `outerWith (· * ·)`.
* `argwhereBy p a` lists the multi-indices of the entries for which `p` holds, as the rows of a
  matrix with `a.ndim` columns (NumPy's `argwhere`).

`diagLast`, `diagonal?`, `diagMatrixAux`, `outerWith` and `argwhereBy` are specifications (`gather`
or `ofFn`); their code, in the `*Impl` twins of `Numeric.NDArray.Diagonal.Impl` substituted by
`@[csimp]` theorems, reads the buffers directly. `diagonalImpl?` is an affine gather whose rows are
the diagonals (`diagStrides`, `diagOffset`): it reads only the entries of the diagonals, whatever
the two axes.
The index maps that the specifications and the code share are in `Numeric.NDArray.Diagonal.Defs`.
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The diagonal at `offset` of the last two axes of `b`, whose shape is `P ++ [n1, n2]`: the entry
at `jp ++ [y]` is the entry of `b` at `jp ++ [y + r0, y + c0]` (`getElem_diagLast`). This is the
specification; the code is `diagLastImpl` (`diagLast_eq_diagLastImpl`). -/
@[expose] noncomputable def diagLast (b : NDArray α) (P : Shape) (n1 n2 : Nat)
    (hs : b.shape = P ++ [n1, n2]) (offset : Int) : NDArray α :=
  b.gather (P ++ [diagLength n1 n2 offset]) (fun j => j.take P.length ++
    [j.getD P.length 0 + (diagStart offset).1, j.getD P.length 0 + (diagStart offset).2])
    fun _ hj => hs ▸ inBounds_diagLast hj

/-- The code of `diagLast` computes `diagLast`. -/
@[csimp] theorem diagLast_eq_diagLastImpl : @diagLast = @diagLastImpl := by
  funext α _ b P n1 n2 hs offset
  refine NDArray.ext (shape_diagLastImpl b P n1 n2 hs offset).symm fun j hj _ => ?_
  have hj' : InBounds j (P ++ [diagLength n1 n2 offset]) := hj
  obtain ⟨jp, y, rfl⟩ : ∃ jp y, j = jp ++ [y] := by
    rcases List.eq_nil_or_concat j with h0 | ⟨jp, y, h0⟩
    · subst h0; have := hj'.length_eq; simp at this
    · exact ⟨jp, y, by simpa using h0⟩
  have hl : jp.length = P.length := by have := hj'.length_eq; simp at this; lia
  rw [getElem_diagLastImpl]
  simp only [diagLast, getElem_gather]
  exact getElem_congr (by rw [List.take_left' hl, ← hl]; simp) _

@[simp] theorem shape_diagLast (b : NDArray α) (P : Shape) (n1 n2 : Nat)
    (hs : b.shape = P ++ [n1, n2]) (offset : Int) :
    (b.diagLast P n1 n2 hs offset).shape = P ++ [diagLength n1 n2 offset] := by
  rfl

/-- The diagonal of the last two axes at `jp ++ [y]` is the entry of `b` at
`jp ++ [y + r0, y + c0]`. -/
theorem getElem_diagLast (b : NDArray α) (P : Shape) (n1 n2 : Nat) (hs : b.shape = P ++ [n1, n2])
    (offset : Int) (jp : List Nat) (y : Nat)
    (h : InBounds (jp ++ [y]) (b.diagLast P n1 n2 hs offset).shape) :
    (b.diagLast P n1 n2 hs offset)[jp ++ [y]] =
      b[jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]]'(hs ▸
        inBounds_diagLast_source (by simpa using h)) := by
  have h' : InBounds (jp ++ [y]) (P ++ [diagLength n1 n2 offset]) := by simpa using h
  have hl : jp.length = P.length := by
    have := h'.length_eq; simp at this; lia
  simp only [diagLast, getElem_gather]
  exact getElem_congr (by rw [List.take_left' hl, ← hl]; simp) _

/-- NumPy's `diagonal(a, offset, axis1, axis2)`: the diagonal at `offset` of the axes `axis1` and
`axis2`, as the last axis, the other axes keeping their order: the entry at `jo ++ [y]` is the entry
of `a` at `diagSource a.ndim i j jo (y + r0) (y + c0)`, where `(r0, c0) = diagStart offset`. `none`
where NumPy raises: fewer than two axes, an axis out of range, or twice the same axis. This is the
specification; the code is `diagonalImpl?` (`diagonal?_eq_diagonalImpl?`). -/
@[expose] noncomputable def diagonal? (a : NDArray α) (offset : Int := 0) (axis1 : Int := 0)
    (axis2 : Int := 1) : Option (NDArray α) :=
  match h1 : normalizeAxis a.ndim axis1, h2 : normalizeAxis a.ndim axis2 with
  | some i, some j =>
    if hij : i = j then none
    else
      some (a.gather (diagOtherShape a.shape i j ++
          [diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset])
        (fun x => diagSource a.shape.length i j (x.take (diagOtherShape a.shape i j).length)
          (x.getD (diagOtherShape a.shape i j).length 0 + (diagStart offset).1)
          (x.getD (diagOtherShape a.shape i j).length 0 + (diagStart offset).2))
        fun _ hx => inBounds_diagSource_take (normalizeAxis_lt h1) (normalizeAxis_lt h2) hij hx)
  | _, _ => none

theorem diagonal?_eq_none_of_not (a : NDArray α) {offset axis1 axis2 : Int}
    (hv : ¬ ∃ i j, normalizeAxis a.ndim axis1 = some i ∧ normalizeAxis a.ndim axis2 = some j ∧ i ≠ j) :
    a.diagonal? offset axis1 axis2 = none ∧ a.diagonalImpl? offset axis1 axis2 = none := by
  constructor
  · unfold diagonal?
    split
    · rename_i i j h1 h2
      split
      · rfl
      · rename_i hij; exact absurd ⟨i, j, h1, h2, hij⟩ hv
    · rfl
  · unfold diagonalImpl?
    split
    · rename_i i j h1 h2
      split
      · rfl
      · rename_i hij; exact absurd ⟨i, j, h1, h2, hij⟩ hv
    · rfl

/-- The shape and the entries of NumPy's `diagonal`: the other axes in order, then the diagonal;
the entry at `jo ++ [y]` is the entry of `a` at `diagSource`. -/
theorem diagonal?_spec (a : NDArray α) {offset axis1 axis2 : Int} {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j)
    (hij : i ≠ j) :
    ∃ d, a.diagonal? offset axis1 axis2 = some d ∧
      ∃ hd : d.shape = diagOtherShape a.shape i j ++
        [diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset],
      ∀ (jo : List Nat) (y : Nat) (hk : InBounds (jo ++ [y]) d.shape),
        d[jo ++ [y]] = a[diagSource a.shape.length i j jo (y + (diagStart offset).1)
          (y + (diagStart offset).2)]'(inBounds_diagSource (normalizeAxis_lt h1)
            (normalizeAxis_lt h2) hij (hd ▸ hk)) := by
  have hi := normalizeAxis_lt h1
  have hj := normalizeAxis_lt h2
  refine ⟨a.gather (diagOtherShape a.shape i j ++
      [diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset])
    (fun x => diagSource a.shape.length i j (x.take (diagOtherShape a.shape i j).length)
      (x.getD (diagOtherShape a.shape i j).length 0 + (diagStart offset).1)
      (x.getD (diagOtherShape a.shape i j).length 0 + (diagStart offset).2))
    (fun _ hx => inBounds_diagSource_take hi hj hij hx), ?_, rfl, ?_⟩
  · unfold diagonal?
    split
    · rename_i i' j' h1' h2'
      rw [h1] at h1'; rw [h2] at h2'
      cases h1'; cases h2'
      simp only [hij, ↓reduceDIte]
    · rename_i hne
      exact absurd h2 (hne i j h1)
  · intro jo y hk
    have hl : jo.length = (diagOtherShape a.shape i j).length := by
      have := hk.length_eq; simp at this; lia
    simp only [getElem_gather]
    exact getElem_congr (by rw [List.take_left' hl, ← hl]; simp) _

/-- The code of `diagonal?` computes `diagonal?`. -/
@[csimp] theorem diagonal?_eq_diagonalImpl? : @diagonal? = @diagonalImpl? := by
  funext α _ a offset axis1 axis2
  by_cases hv : ∃ i j, normalizeAxis a.ndim axis1 = some i ∧ normalizeAxis a.ndim axis2 = some j ∧
      i ≠ j
  · obtain ⟨i, j, h1, h2, hij⟩ := hv
    obtain ⟨d, hd, hs, he⟩ := diagonal?_spec a (offset := offset) h1 h2 hij
    obtain ⟨d', hd', hs', he'⟩ := diagonalImpl?_spec a (offset := offset) h1 h2 hij
    rw [hd, hd']
    congr 1
    refine NDArray.ext (hs.trans hs'.symm) fun x hx hx' => ?_
    obtain ⟨jo, y, rfl⟩ : ∃ jo y, x = jo ++ [y] := by
      rcases List.eq_nil_or_concat x with h0 | ⟨jo, y, h0⟩
      · subst h0; have := hx.length_eq; rw [hs] at this; simp at this
      · exact ⟨jo, y, by simpa using h0⟩
    rw [he, he']
  · exact (diagonal?_eq_none_of_not a hv).1.trans (diagonal?_eq_none_of_not a hv).2.symm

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
@[expose] def trace? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) (offset : Int := 0)
    (axis1 : Int := 0) (axis2 : Int := 1) : Option (NDArray α) :=
  (a.diagonal? offset axis1 axis2).map fun d => d.sum (some [-1])

/-- The `m × m` matrix, `m = n + r0 + c0`, with the entries of `v` (of shape `[n]`) on the diagonal
starting at row `r0` and column `c0`, and `0` elsewhere. This is the specification; the code is
`diagMatrixAuxImpl` (`diagMatrixAux_eq_diagMatrixAuxImpl`). -/
@[expose] noncomputable def diagMatrixAux [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n])
    (r0 c0 : Nat) (h0 : r0 = 0 ∨ c0 = 0) : NDArray α :=
  ofFn [n + r0 + c0, n + r0 + c0] fun j hj =>
    if h : r0 ≤ j.getD 0 0 ∧ c0 ≤ j.getD 1 0 ∧ j.getD 0 0 - r0 = j.getD 1 0 - c0 then
      v[[j.getD 1 0 - c0]]'(by
        rw [hs]
        exact inBounds_single_iff.2
          (diagMatrixAux_lt (inBounds_pair hj).2.1 (inBounds_pair hj).2.2 h0 h))
    else 0

/-- The code of `diagMatrixAux` computes `diagMatrixAux`. -/
@[csimp] theorem diagMatrixAux_eq_diagMatrixAuxImpl : @diagMatrixAux = @diagMatrixAuxImpl := by
  funext α _ _ v n hs r0 c0 h0
  refine NDArray.ext (shape_diagMatrixAuxImpl v n hs r0 c0 h0).symm fun j hj _ => ?_
  obtain ⟨r, c, rfl⟩ : ∃ r c, j = [r, c] := ⟨_, _, (inBounds_pair hj).1⟩
  rw [getElem_diagMatrixAuxImpl]
  simp only [diagMatrixAux, getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]

/-- The square matrix of size `n + |offset|` with the entries of `v` (of length `n`) on its diagonal
at `offset`, and `0` elsewhere. -/
@[expose] def diagMatrix [Zero α] (v : NDArray α) (hv : v.ndim = 1) (offset : Int) : NDArray α :=
  v.diagMatrixAux (v.shape.getD 0 0) (eq_singleton_of_length hv) (diagStart offset).1
    (diagStart offset).2 (diagStart_zero offset)

/-- NumPy's `diag(v, k)`: for a 1-dimensional `v`, the square matrix with `v` on its diagonal at `k`
(`diagMatrix`); for a matrix, its diagonal at `k`. `none` for other numbers of axes. -/
@[expose] def diag? [Zero α] (v : NDArray α) (k : Int := 0) : Option (NDArray α) :=
  if hv : v.ndim = 1 then some (v.diagMatrix hv k)
  else if v.ndim = 2 then v.diagonal? k
  else none

/-! ### Outer products -/

/-- The matrix of `f x y` for the entries `x` of `a` and `y` of `b` in row-major order: NumPy's
`outer` for `f = (· * ·)`. This is the specification; the code is `outerWithImpl`
(`outerWith_eq_outerWithImpl`). -/
@[expose] noncomputable def outerWith {β : Type v} {γ : Type w} [Storage β] [Storage γ]
    (f : α → β → γ) (a : NDArray α) (b : NDArray β) : NDArray γ :=
  ofFn [a.shape.size, b.shape.size] fun j hj =>
    f (a.toArray[j.getD 0 0]'(by rw [size_toArray]; exact (inBounds_pair hj).2.1))
      (b.toArray[j.getD 1 0]'(by rw [size_toArray]; exact (inBounds_pair hj).2.2))

/-- The code of `outerWith` computes `outerWith`. -/
@[csimp] theorem outerWith_eq_outerWithImpl : @outerWith = @outerWithImpl := by
  funext α _ β γ _ _ f a b
  refine NDArray.ext (shape_outerWithImpl f a b).symm fun j hj _ => ?_
  obtain ⟨r, c, rfl⟩ : ∃ r c, j = [r, c] := ⟨_, _, (inBounds_pair hj).1⟩
  rw [getElem_outerWithImpl]
  simp only [outerWith, getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]

/-- NumPy's `outer(a, b)`. -/
@[expose, specialize] def outer [Mul α] (a b : NDArray α) : NDArray α := outerWith (· * ·) a b

/-! ### `argwhere` -/

/-- The multi-indices of the entries of `a` for which `p` holds, in row-major order, as the rows of
a matrix with `a.ndim` columns (`getElem_argwhereBy`). This is the specification; the code is
`argwhereByImpl` (`argwhereBy_eq_argwhereByImpl`). -/
@[expose] noncomputable def argwhereBy (p : α → Bool) (a : NDArray α) : NDArray Nat :=
  ofFn [(nonzeroIndicesBy p a).length, a.ndim] fun j hj =>
    ((nonzeroIndicesBy p a)[j.getD 0 0]'(inBounds_pair hj).2.1).getD (j.getD 1 0) 0

/-- The code of `argwhereBy` computes `argwhereBy`. -/
@[csimp] theorem argwhereBy_eq_argwhereByImpl : @argwhereBy = @argwhereByImpl := by
  funext α _ p a
  refine NDArray.ext (shape_argwhereByImpl p a).symm fun j hj _ => ?_
  obtain ⟨r, d, rfl⟩ : ∃ r d, j = [r, d] := ⟨_, _, (inBounds_pair hj).1⟩
  rw [getElem_argwhereByImpl]
  simp only [argwhereBy, getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]

/-- NumPy's `argwhere(a)`: the multi-indices of the nonzero entries, as rows. -/
@[expose, specialize] def argwhere [Truthy α] (a : NDArray α) : NDArray Nat :=
  argwhereBy Truthy.isNonzero a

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
