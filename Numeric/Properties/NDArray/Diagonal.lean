/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.NDArray.Diagonal
public import Numeric.Properties.NDArray.Search
import all Numeric.NDArray.Diagonal
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import Numeric.Properties.NDArray.Linalg

/-!
# Properties of `Numeric.NDArray.Diagonal`

* `getElem_diagLast` (in `Numeric.NDArray.Diagonal`, which needs it for the `@[csimp]` theorem of
  `diagonal?`): the diagonal of the last two axes at `jp ++ [y]` is the entry at
  `jp ++ [y + r0, y + c0]`; so is `diagonal?_spec`.
* `isSome_diagonal?_iff`, `shape_diagonal?`, `getElem_diagonal?`: NumPy's `diagonal` succeeds when
  both axes are in range and different; its entry at `jo ++ [y]` is the entry of `a` at
  `diagSource`, which puts `jo` on the other axes, in order, and `y + r0`, `y + c0` on the two axes.
* `isSome_trace?_iff`, `shape_trace?`, `getElem_trace?`: the entry of NumPy's `trace` at `jo` is the
  sum of the diagonal of `jo`, accumulated from `0` from left to right (`getElem_trace?_matrix` for
  a matrix). It is the sum along the last axis of the diagonal (`getElem_sum_last`).
* `isSome_diag?_iff`, `getElem_diagMatrix`, `getElem_diag?_matrix`: `diag` of a vector and of a
  matrix.
* `getElem_outerWith`, `getElem_outer`, `getElem_argwhereBy` and `getElem_argwhere` give the
  entries of `outer` and `argwhere`.
-/

public section

universe u v w

namespace Numeric

open Shape

/-! ### Sums along the last axis -/

/-- The mask of the last of `n + 1` axes. -/
theorem axisMask_neg_one (n : Nat) : axisMask (n + 1) (some [-1]) = some (blockMask n 1 0) := by
  have hm : (List.range (n + 1)).map (fun x => decide (x = n)) = blockMask n 1 0 := by
    rw [List.range_succ, List.map_append, blockMask]
    have hr : (List.range n).map (fun x => decide (x = n)) = List.replicate n false := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp, fun b hb => ?_⟩
      simp only [List.mem_map, List.mem_range] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      simp only [decide_eq_false_iff_not]
      lia
    rw [hr]
    simp
  have hn : normalizeAxis (n + 1) (-1) = some n := by
    unfold normalizeAxis; simp; lia
  simp [axisMask, hn, hm]

namespace NDArray

variable {α : Type u} [Storage α]

/-- The sum along the last axis of an array of shape `O ++ [L]` has the shape `O`. -/
theorem shape_sum_last [Add α] [Zero α] [PairwiseSumOps α] (d : NDArray α) {O : Shape} {L : Nat}
    (hd : d.shape = O ++ [L]) : (d.sum (some [-1])).shape = O := by
  have hn : d.ndim = O.length + 1 := by simp [ndim, hd]
  rw [shape_sum d (by rw [hn]; exact axisMask_neg_one O.length)]
  simp only [reduceShape, Bool.false_eq_true, ↓reduceIte, hd]
  rw [keptShape_blockMask (by simp)]
  simp

/-- The entries of the sum along the last axis of an array of shape `O ++ [L]`: the entry at `jo`
is NumPy's pairwise sum of `d[jo ++ [0]], …, d[jo ++ [L-1]]`, as one run (`sumRuns L L`). -/
theorem getElem_sum_last [Add α] [Zero α] [PairwiseSumOps α] (d : NDArray α) {O : Shape} {L : Nat}
    (hd : d.shape = O ++ [L]) (jo : List Nat) (hjo : InBounds jo (d.sum (some [-1])).shape) :
    (d.sum (some [-1]))[jo] = sumRuns L L (List.ofFn fun y : Fin L =>
      d[jo ++ [y.val]]'(hd ▸ inBounds_append (shape_sum_last d hd ▸ hjo) ⟨y.isLt, trivial⟩)) := by
  have hn : d.ndim = O.length + 1 := by simp [ndim, hd]
  have hm : axisMask d.ndim (some [-1]) = some (blockMask O.length 1 0) := by
    rw [hn]; exact axisMask_neg_one O.length
  have hjo' : InBounds jo O := shape_sum_last d hd ▸ hjo
  have hrun : runLength (blockMask O.length 1 0) d.shape = L := by
    rw [runLength_blockMask (by simp [hd])]
    simp [blockInner, blockMid, hd]
  rw [getElem_sum d hm false]
  simp only [hrun]
  congr 1
  have hred : (blockMask O.length 1 0).length = d.ndim := length_axisMask hm
  have hsz : (d.fiber (blockMask O.length 1 0) hred (reduceKept (blockMask O.length 1 0) false jo)
      (inBounds_reduceKept (by
        rw [← shape_sum d hm]; exact hjo))).toArray.size = L := by
    rw [size_toArray, shape_fiber, hd, reducedShape_blockMask (by simp)]
    simp
  apply List.ext_getElem (by simp [toList, hsz])
  intro y h₁ h₂
  rw [List.getElem_ofFn]
  simp only [toList, Array.getElem_toList]
  rw [getElem_toArray, getElem_fiber]
  apply getElem_congr
  have hrd : reducedShape (blockMask O.length 1 0) d.shape = [L] := by
    rw [hd, reducedShape_blockMask (by simp)]
    simp
  rw [shape_fiber, hrd]
  simp only [unflattenIndex_singleton, reduceKept, Bool.false_eq_true, ↓reduceIte]
  have ht : jo.take O.length = jo := List.take_of_length_le (Nat.le_of_eq hjo'.length_eq)
  have hdr : jo.drop O.length = [] := List.drop_of_length_le (Nat.le_of_eq hjo'.length_eq)
  rw [interleave_blockMask (by simp [hjo'.length_eq]) (by simp), ht, hdr, List.append_nil]

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### `diagonal?` -/

theorem diagonal?_eq_none_of_eq (a : NDArray α) {offset axis1 axis2 : Int} {i : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some i) :
    a.diagonal? offset axis1 axis2 = none := by
  unfold diagonal?
  split
  · rename_i i' j' h1' h2'
    rw [h1] at h1'; rw [h2] at h2'
    cases h1'; cases h2'
    simp
  · rfl

theorem diagonal?_eq_none_of_axis (a : NDArray α) {offset axis1 axis2 : Int}
    (h : normalizeAxis a.ndim axis1 = none ∨ normalizeAxis a.ndim axis2 = none) :
    a.diagonal? offset axis1 axis2 = none := by
  unfold diagonal?
  split
  · rename_i h1 h2
    rcases h with h | h
    · rw [h] at h1; cases h1
    · rw [h] at h2; cases h2
  · rfl

theorem trace?_eq [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) (offset axis1 axis2 : Int) :
    a.trace? offset axis1 axis2 = (a.diagonal? offset axis1 axis2).map fun d => d.sum (some [-1]) :=
  by rfl

/-- `diagonal?` succeeds exactly when both axes are in range and different. -/
theorem isSome_diagonal?_iff (a : NDArray α) (offset axis1 axis2 : Int) :
    (a.diagonal? offset axis1 axis2).isSome ↔ ∃ i j, normalizeAxis a.ndim axis1 = some i ∧
      normalizeAxis a.ndim axis2 = some j ∧ i ≠ j := by
  constructor
  · intro h
    cases h1 : normalizeAxis a.ndim axis1 with
    | none => rw [diagonal?_eq_none_of_axis a (Or.inl h1)] at h; cases h
    | some i =>
      cases h2 : normalizeAxis a.ndim axis2 with
      | none => rw [diagonal?_eq_none_of_axis a (Or.inr h2)] at h; cases h
      | some j =>
        refine ⟨i, j, rfl, rfl, fun hij => ?_⟩
        subst hij
        rw [diagonal?_eq_none_of_eq a h1 h2] at h; cases h
  · rintro ⟨i, j, h1, h2, hij⟩
    obtain ⟨d, hd, -⟩ := diagonal?_spec a (offset := offset) h1 h2 hij
    rw [hd]; rfl

/-- When `diagonal?` succeeds, its two axes are different. -/
theorem ne_of_diagonal? {a d : NDArray α} {offset axis1 axis2 : Int}
    (h : a.diagonal? offset axis1 axis2 = some d) {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j) :
    i ≠ j := by
  rintro rfl
  rw [diagonal?_eq_none_of_eq a h1 h2] at h
  cases h

/-- The shape of NumPy's `diagonal`: the other axes in order, then the diagonal. -/
theorem shape_diagonal? {a d : NDArray α} {offset axis1 axis2 : Int}
    (h : a.diagonal? offset axis1 axis2 = some d) {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j) :
    d.shape = diagOtherShape a.shape i j ++
      [diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset] := by
  obtain ⟨d', hd', hs, -⟩ := diagonal?_spec a (offset := offset) h1 h2 (ne_of_diagonal? h h1 h2)
  have e := Option.some.inj (h.symm.trans hd')
  subst e
  exact hs

/-- The entries of NumPy's `diagonal`: the entry at `jo ++ [y]` is the entry of `a` at
`diagSource`, which puts `jo` on the other axes, in order, and `y + r0`, `y + c0` on the axes `i`
and `j`, where `(r0, c0) = diagStart offset`. -/
theorem getElem_diagonal? {a d : NDArray α} {offset axis1 axis2 : Int}
    (h : a.diagonal? offset axis1 axis2 = some d) {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j)
    (jo : List Nat) (y : Nat) (hk : InBounds (jo ++ [y]) d.shape) :
    d[jo ++ [y]] = a[diagSource a.shape.length i j jo (y + (diagStart offset).1)
      (y + (diagStart offset).2)]'(inBounds_diagSource (normalizeAxis_lt h1)
        (normalizeAxis_lt h2) (ne_of_diagonal? h h1 h2) (shape_diagonal? h h1 h2 ▸ hk)) := by
  obtain ⟨d', hd', hs, hget⟩ :=
    diagonal?_spec a (offset := offset) h1 h2 (ne_of_diagonal? h h1 h2)
  have e := Option.some.inj (h.symm.trans hd')
  subst e
  exact hget jo y hk

/-- `diagonal!` is `diagonal?` when the axes are valid. -/
theorem diagonal!_eq_of_diagonal? {a d : NDArray α} {offset axis1 axis2 : Int}
    (h : a.diagonal? offset axis1 axis2 = some d) : a.diagonal! offset axis1 axis2 = d := by
  unfold diagonal!
  rw [h]

/-! ### `trace` -/

/-- `trace?` succeeds exactly when both axes are in range and different. -/
theorem isSome_trace?_iff [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α) (offset axis1 axis2 : Int) :
    (a.trace? offset axis1 axis2).isSome ↔ ∃ i j, normalizeAxis a.ndim axis1 = some i ∧
      normalizeAxis a.ndim axis2 = some j ∧ i ≠ j := by
  rw [trace?_eq, Option.isSome_map]
  exact isSome_diagonal?_iff a offset axis1 axis2

theorem exists_diagonal?_of_trace? [Add α] [Zero α] [PairwiseSumOps α] {a t : NDArray α} {offset axis1 axis2 : Int}
    (h : a.trace? offset axis1 axis2 = some t) :
    ∃ d, a.diagonal? offset axis1 axis2 = some d ∧ d.sum (some [-1]) = t := by
  rw [trace?_eq] at h
  exact Option.map_eq_some_iff.1 h

/-- When `trace?` succeeds, its two axes are different. -/
theorem ne_of_trace? [Add α] [Zero α] [PairwiseSumOps α] {a t : NDArray α} {offset axis1 axis2 : Int}
    (h : a.trace? offset axis1 axis2 = some t) {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j) :
    i ≠ j := by
  obtain ⟨d, hd, -⟩ := exists_diagonal?_of_trace? h
  exact ne_of_diagonal? hd h1 h2

/-- The shape of NumPy's `trace`: the axes other than `i` and `j`, in order. -/
theorem shape_trace? [Add α] [Zero α] [PairwiseSumOps α] {a t : NDArray α} {offset axis1 axis2 : Int}
    (h : a.trace? offset axis1 axis2 = some t) {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j) :
    t.shape = diagOtherShape a.shape i j := by
  obtain ⟨d, hd, rfl⟩ := exists_diagonal?_of_trace? h
  exact shape_sum_last d (shape_diagonal? hd h1 h2)

/-- The entries of NumPy's `trace`: with `L` entries on the diagonal at `offset` of the axes `i`
and `j`, and `(r0, c0) = diagStart offset`, the entry at `jo` is NumPy's pairwise sum, as one run
(`sumRuns L L`), of the entries of `a` at `diagSource` (`jo` on the other axes, `y + r0` and `y + c0`
on the axes `i` and `j`), `y` going from `0` to `L - 1`. -/
theorem getElem_trace? [Add α] [Zero α] [PairwiseSumOps α] {a t : NDArray α}
    {offset axis1 axis2 : Int} (h : a.trace? offset axis1 axis2 = some t) {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j)
    (jo : List Nat) (hjo : InBounds jo t.shape) :
    t[jo] = sumRuns (diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset)
      (diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset)
      (List.ofFn fun y : Fin (diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset) =>
        a[diagSource a.shape.length i j jo (y + (diagStart offset).1)
          (y + (diagStart offset).2)]'(inBounds_diagSource (normalizeAxis_lt h1)
            (normalizeAxis_lt h2) (ne_of_trace? h h1 h2)
            (inBounds_append (shape_trace? h h1 h2 ▸ hjo) ⟨y.isLt, trivial⟩))) := by
  obtain ⟨d, hd, rfl⟩ := exists_diagonal?_of_trace? h
  rw [getElem_sum_last d (shape_diagonal? hd h1 h2)]
  congr 1
  apply List.ext_getElem (by simp)
  intro y h₁ h₂
  simp only [List.getElem_ofFn]
  exact getElem_diagonal? hd h1 h2 jo y _

/-- The trace of a matrix of shape `[n1, n2]` (axes `0` and `1`, the defaults): the 0-dimensional
array of NumPy's pairwise sum, as one run (`sumRuns L L`), of its entries
`a[[y + r0, y + c0]]` over the diagonal at `offset`, where `(r0, c0) = diagStart offset`. -/
theorem getElem_trace?_matrix [Add α] [Zero α] [PairwiseSumOps α] {a t : NDArray α} {offset : Int}
    (h : a.trace? offset 0 1 = some t) {n1 n2 : Nat} (ha : a.shape = [n1, n2])
    (hjo : InBounds [] t.shape) :
    t[([] : List Nat)] = sumRuns (diagLength n1 n2 offset) (diagLength n1 n2 offset)
      (List.ofFn fun y : Fin (diagLength n1 n2 offset) =>
        a[[y + (diagStart offset).1, y + (diagStart offset).2]]'(by
          have := lt_of_lt_diagLength y.isLt
          rw [ha]; exact ⟨this.1, this.2, trivial⟩)) := by
  have h1 : normalizeAxis a.ndim 0 = some 0 := by simp [normalizeAxis, ndim, ha]
  have h2 : normalizeAxis a.ndim 1 = some 1 := by simp [normalizeAxis, ndim, ha]
  rw [getElem_trace? h h1 h2 [] hjo]
  have hn : diagLength (a.shape.getD 0 0) (a.shape.getD 1 0) offset = diagLength n1 n2 offset := by
    simp [ha]
  have hs : a.shape.length = 2 := by rw [ha]; rfl
  have e : ∀ y : Nat, diagSource a.shape.length 0 1 [] (y + (diagStart offset).1)
      (y + (diagStart offset).2) = [y + (diagStart offset).1, y + (diagStart offset).2] := by
    intro y
    rw [diagSource, hs, List.nil_append]
    rw [show diagPerm 2 0 1 = List.range 2 from diagPerm_last 0, permuteSource_range (by simp)]
  have key : ∀ (L L' : Nat) (hL : L = L') (f : Fin L → α) (g : Fin L' → α),
      (∀ (y : Nat) (h₁ : y < L) (h₂ : y < L'), f ⟨y, h₁⟩ = g ⟨y, h₂⟩) →
      sumRuns L L (List.ofFn f) = sumRuns L' L' (List.ofFn g) := by
    intro L L' hL f g hfg
    subst hL
    congr 2
    funext y
    exact hfg y.1 y.2 y.2
  exact key _ _ hn _ _ fun y _ _ => getElem_congr (e y) _

/-! ### `diag` -/

@[simp] theorem shape_diagMatrix [Zero α] (v : NDArray α) (hv : v.ndim = 1) (offset : Int) :
    (v.diagMatrix hv offset).shape =
      [v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2,
        v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2] := by
  rfl

/-- The matrix with the diagonal `v` at `offset`: the entry at `[r, c]` is `v[[c - c0]]` on the
diagonal (`r - r0 = c - c0`) and `0` elsewhere. -/
theorem getElem_diagMatrix [Zero α] (v : NDArray α) (hv : v.ndim = 1) (offset : Int) (r c : Nat)
    (h : InBounds [r, c] (v.diagMatrix hv offset).shape) :
    (v.diagMatrix hv offset)[[r, c]] =
      if hd : (diagStart offset).1 ≤ r ∧ (diagStart offset).2 ≤ c ∧
          r - (diagStart offset).1 = c - (diagStart offset).2 then
        v[[c - (diagStart offset).2]]'(by
          have hs := eq_singleton_of_length hv
          have h' := inBounds_pair_iff.1 (by simpa only [shape_diagMatrix] using h)
          have := diagStart_zero offset
          rw [hs, inBounds_single_iff]
          lia)
      else 0 := by
  simp only [diagMatrix, diagMatrixAux, getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]

theorem diag?_of_ndim_one [Zero α] (v : NDArray α) (hv : v.ndim = 1) (k : Int) :
    v.diag? k = some (v.diagMatrix hv k) := by
  simp [diag?, hv]

theorem diag?_of_ndim_two [Zero α] (v : NDArray α) (hv : v.ndim = 2) (k : Int) :
    v.diag? k = v.diagonal? k := by
  simp [diag?, hv]

theorem diag?_eq_none [Zero α] (v : NDArray α) (h1 : v.ndim ≠ 1) (h2 : v.ndim ≠ 2) (k : Int) :
    v.diag? k = none := by
  simp [diag?, h1, h2]

/-! ### `outer` -/

@[simp] theorem shape_outerWith {β : Type v} {γ : Type w} [Storage β] [Storage γ]
    (f : α → β → γ) (a : NDArray α) (b : NDArray β) :
    (outerWith f a b).shape = [a.shape.size, b.shape.size] := by
  rfl

/-- The entry `[i, j]` of the outer product is `f` of the entries `i` of `a` and `j` of `b` in
row-major order. -/
theorem getElem_outerWith {β : Type v} {γ : Type w} [Storage β] [Storage γ]
    (f : α → β → γ) (a : NDArray α) (b : NDArray β) (i j : Nat)
    (h : InBounds [i, j] (outerWith f a b).shape) :
    (outerWith f a b)[[i, j]] =
      f (a.toArray[i]'(by
          have := inBounds_pair_iff.1 (by simpa only [shape_outerWith] using h)
          simpa using this.1))
        (b.toArray[j]'(by
          have := inBounds_pair_iff.1 (by simpa only [shape_outerWith] using h)
          simpa using this.2)) := by
  simp only [outerWith, getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]

/-- `diag?` succeeds exactly on vectors and matrices. -/
theorem isSome_diag?_iff [Zero α] (v : NDArray α) (k : Int) :
    (v.diag? k).isSome ↔ v.ndim = 1 ∨ v.ndim = 2 := by
  by_cases h1 : v.ndim = 1
  · simp [diag?_of_ndim_one v h1, h1]
  · by_cases h2 : v.ndim = 2
    · rw [diag?_of_ndim_two v h2, isSome_diagonal?_iff]
      refine iff_of_true ⟨0, 1, ?_, ?_, by decide⟩ (Or.inr h2)
      · simp [normalizeAxis, h2]
      · simp [normalizeAxis, h2]
    · simp [diag?_eq_none v h1 h2 k, h1, h2]

/-- The diagonal of a matrix of shape `[n1, n2]`, as `diag?` returns it: the vector of length
`diagLength n1 n2 k` whose entry `y` is `v[[y + r0, y + c0]]`, where `(r0, c0) = diagStart k`. -/
theorem getElem_diag?_matrix [Zero α] {v d : NDArray α} {k : Int} (h : v.diag? k = some d)
    {n1 n2 : Nat} (hv : v.shape = [n1, n2]) :
    ∃ hd : d.shape = [diagLength n1 n2 k], ∀ (y : Nat) (hy : InBounds [y] d.shape),
      d[[y]] = v[[y + (diagStart k).1, y + (diagStart k).2]]'(by
        have := lt_of_lt_diagLength (inBounds_single_iff.1 (hd ▸ hy))
        rw [hv]; exact ⟨this.1, this.2, trivial⟩) := by
  have h2 : v.ndim = 2 := by simp [ndim, hv]
  rw [diag?_of_ndim_two v h2] at h
  have h1 : normalizeAxis v.ndim 0 = some 0 := by simp [normalizeAxis, h2]
  have h1' : normalizeAxis v.ndim 1 = some 1 := by simp [normalizeAxis, h2]
  have hs := shape_diagonal? h h1 h1'
  have hd : d.shape = [diagLength n1 n2 k] := by
    rw [hs, hv]
    simp only [diagOtherShape, List.length_cons, List.length_nil]
    rw [show (List.range 2).filter (fun m => m != 0 && m != 1) = [] by decide]
    rfl
  refine ⟨hd, fun y hy => ?_⟩
  have e := getElem_diagonal? h h1 h1' [] y (by simpa using hy)
  simp only [List.nil_append] at e
  rw [e]
  apply getElem_congr
  have hl : v.shape.length = 2 := by rw [hv]; rfl
  rw [diagSource, hl, List.nil_append,
    show diagPerm 2 0 1 = List.range 2 from diagPerm_last 0, permuteSource_range (by simp)]

/-- The shape of NumPy's `outer`: the numbers of entries of `a` and of `b`. -/
@[simp] theorem shape_outer [Mul α] (a b : NDArray α) :
    (outer a b).shape = [a.shape.size, b.shape.size] := by
  rfl

/-- The entry `[i, j]` of NumPy's `outer` is the product of the entries `i` of `a` and `j` of `b`
in row-major order. -/
theorem getElem_outer [Mul α] (a b : NDArray α) (i j : Nat) (h : InBounds [i, j] (outer a b).shape) :
    (outer a b)[[i, j]] =
      a.toArray[i]'(by
          have := inBounds_pair_iff.1 (by simpa only [shape_outer] using h)
          simpa using this.1) *
        b.toArray[j]'(by
          have := inBounds_pair_iff.1 (by simpa only [shape_outer] using h)
          simpa using this.2) :=
  getElem_outerWith (· * ·) a b i j h

/-! ### `argwhere` -/

@[simp] theorem shape_argwhereBy (p : α → Bool) (a : NDArray α) :
    (argwhereBy p a).shape = [(nonzeroIndicesBy p a).length, a.ndim] := by
  rfl

/-- Row `r` of `argwhere` is the `r`-th multi-index, in row-major order, of an entry for which `p`
holds. -/
theorem getElem_argwhereBy (p : α → Bool) (a : NDArray α) (r d : Nat)
    (h : InBounds [r, d] (argwhereBy p a).shape) :
    (argwhereBy p a)[[r, d]] =
      ((nonzeroIndicesBy p a)[r]'(by
        exact (inBounds_pair_iff.1 (by simpa only [shape_argwhereBy] using h)).1)).getD d 0 := by
  simp only [argwhereBy, getElem_ofFn, List.getD_cons_zero, List.getD_cons_succ]

/-- NumPy's `argwhere` lists the multi-indices of the nonzero entries. -/
theorem argwhere_eq [Truthy α] (a : NDArray α) : argwhere a = argwhereBy Truthy.isNonzero a := by
  rfl

/-- The shape of NumPy's `argwhere`: one row per nonzero entry, one column per axis. -/
@[simp] theorem shape_argwhere [Truthy α] (a : NDArray α) :
    (argwhere a).shape = [(nonzeroIndicesBy Truthy.isNonzero a).length, a.ndim] := by
  rw [argwhere_eq, shape_argwhereBy]

/-- Row `r` of NumPy's `argwhere` is the `r`-th multi-index, in row-major order, of a nonzero
entry. -/
theorem getElem_argwhere [Truthy α] (a : NDArray α) (r d : Nat)
    (h : InBounds [r, d] (argwhere a).shape) :
    (argwhere a)[[r, d]] =
      ((nonzeroIndicesBy Truthy.isNonzero a)[r]'(by
        exact (inBounds_pair_iff.1 (by simpa only [shape_argwhere] using h)).1)).getD d 0 := by
  rw [getElem_of_eq (argwhere_eq a), getElem_argwhereBy]

end NDArray

namespace AnyNDArray

/-- `AnyNDArray.diagonal?` is `NDArray.diagonal?` on the array of its data type, and fails exactly
when that fails. -/
theorem diagonal?_eq (a : AnyNDArray) (offset axis1 axis2 : Int) :
    a.diagonal? offset axis1 axis2 = match a.arr.diagonal? offset axis1 axis2 with
      | some d => .ok ⟨a.dtype, d⟩
      | none => .error s!"diagonal: invalid axes {axis1} and {axis2} for an array with \
          {a.arr.ndim} axes" := by
  rfl

/-- When `NDArray.diagonal?` succeeds, `AnyNDArray.diagonal?` returns its result, of the same data
type. -/
theorem diagonal?_eq_ok {a : AnyNDArray} {offset axis1 axis2 : Int} {d : NDArray a.dtype.type}
    (h : a.arr.diagonal? offset axis1 axis2 = some d) :
    a.diagonal? offset axis1 axis2 = .ok ⟨a.dtype, d⟩ := by
  simp [diagonal?_eq, h]

/-- `AnyNDArray.trace?` sums the diagonals along their last axis, as `sum?` with its data type
`dtype`. -/
theorem trace?_eq (a : AnyNDArray) (offset axis1 axis2 : Int) (dtype : Option DType) :
    a.trace? offset axis1 axis2 dtype =
      (a.diagonal? offset axis1 axis2).bind fun d => d.sum? (some [-1]) false dtype := by
  rfl

end AnyNDArray

end Numeric
