/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Diagonal
public import Numeric.Spec.NDArray.Search
import all Numeric.NDArray.Diagonal
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import Numeric.Spec.NDArray.Linalg

/-!
# Properties of `Numeric.NDArray.Diagonal`

* `getElem_diagLast`: the diagonal of the last two axes at `jp ++ [y]` is the entry at
  `jp ++ [y + r0, y + c0]`.
* `getElem_diagonal?`: the entry of NumPy's `diagonal` at `jo ++ [y]` is the entry of `a` at
  `diagSource`, which puts `jo` on the other axes, in order, and `y + r0`, `y + c0` on the two axes.
* `getElem_diagMatrix`, `getElem_outerWith` and `getElem_argwhereBy` give the entries of `diag` of a
  vector, `outer` and `argwhere`.
-/

public section

universe u v w

namespace Numeric

open Shape

/-- The multi-index of `a` (with `n` axes) on the diagonal of the axes `i` and `j`: `jo` on the
other axes in order, `p` on the axis `i` and `q` on the axis `j`. -/
@[expose] def diagSource (n i j : Nat) (jo : List Nat) (p q : Nat) : List Nat :=
  NDArray.permuteSource (diagPerm n i j) n (jo ++ [p, q])

/-- The lengths of the axes of `s` other than `i` and `j`, in order. -/
@[expose] def diagOtherShape (s : Shape) (i j : Nat) : Shape :=
  ((List.range s.length).filter fun m => m != i && m != j).map fun m => s.getD m 0

theorem diagPerm_last (i : Nat) : diagPerm (i + 2) i (i + 1) = List.range (i + 2) := by
  have hf : (List.range (i + 2)).filter (fun m => m != i && m != i + 1) = List.range i := by
    rw [List.range_succ, List.range_succ, List.filter_append, List.filter_append]
    simp only [List.filter_cons, List.filter_nil, bne_self_eq_false, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    apply List.filter_eq_self.2
    intro m hm
    simp only [List.mem_range] at hm
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor <;> lia
  rw [diagPerm, hf, List.range_succ, List.range_succ, List.append_assoc]
  rfl

theorem idxOf_range {n k : Nat} (hk : k < n) : (List.range n).idxOf k = k := by
  have h := List.nodup_range.idxOf_getElem k (by simpa using hk)
  simpa using h

theorem permuteSource_range {n : Nat} {x : List Nat} (hx : x.length = n) :
    NDArray.permuteSource (List.range n) n x = x := by
  apply List.ext_getElem (by simp [NDArray.permuteSource, hx])
  intro k h1 h2
  have hk : k < n := by simpa [NDArray.permuteSource] using h1
  simp [NDArray.permuteSource, idxOf_range hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]

theorem diagOtherShape_last {s : Shape} {i : Nat} (hs : s.length = i + 2) :
    diagOtherShape s i (i + 1) = s.take i := by
  have h := diagPerm_last i
  have hf : (List.range s.length).filter (fun m => m != i && m != i + 1) = List.range i := by
    rw [hs]
    have := congrArg (List.take i) h
    simp only [diagPerm] at this
    rw [List.take_append_of_le_length, List.take_of_length_le] at this
    · rw [this, List.take_range]; simp
    · have := congrArg List.length h
      simp only [diagPerm, List.length_append, List.length_cons, List.length_nil,
        List.length_range] at this
      lia
    · have := congrArg List.length h
      simp only [diagPerm, List.length_append, List.length_cons, List.length_nil,
        List.length_range] at this
      lia
  rw [diagOtherShape, hf]
  apply List.ext_getElem (by simp [hs])
  intro k h1 h2
  have hk : k < i := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < s.length by lia)]

theorem inBounds_diagLast_source {P : Shape} {n1 n2 : Nat} {offset : Int} {jp : List Nat} {y : Nat}
    (h : InBounds (jp ++ [y]) (P ++ [diagLength n1 n2 offset])) :
    InBounds (jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]) (P ++ [n1, n2]) := by
  have hl : jp.length = P.length := by
    have := h.length_eq; simp at this; lia
  have h1 := h.append_left hl
  have h2 := h.append_right hl
  have hy : y < diagLength n1 n2 offset := by simpa [inBounds_iff] using h2
  have := lt_of_lt_diagLength hy
  exact inBounds_append h1 ⟨by lia, by lia, trivial⟩

theorem permuteShape_diagPerm (s : Shape) (i j : Nat) :
    NDArray.permuteShape s (diagPerm s.length i j) =
      diagOtherShape s i j ++ [s.getD i 0, s.getD j 0] := by
  simp [NDArray.permuteShape, diagPerm, diagOtherShape]

theorem inBounds_pair_iff {r c m n : Nat} : InBounds [r, c] [m, n] ↔ r < m ∧ c < n := by
  simp [InBounds]

theorem inBounds_single_iff {r m : Nat} : InBounds [r] [m] ↔ r < m := by
  simp [InBounds]

/-- The source of an entry of the diagonal is inside the array. -/
theorem inBounds_diagSource {s : Shape} {i j : Nat} (hi : i < s.length) (hj : j < s.length)
    (hij : i ≠ j) {offset : Int} {jo : List Nat} {y : Nat}
    (h : InBounds (jo ++ [y]) (diagOtherShape s i j ++
      [diagLength (s.getD i 0) (s.getD j 0) offset])) :
    InBounds (diagSource s.length i j jo (y + (diagStart offset).1) (y + (diagStart offset).2)) s :=
  NDArray.inBounds_permuteSource (isPermutation_diagPerm hi hj hij)
    (by rw [permuteShape_diagPerm]; exact inBounds_diagLast_source h)

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### `diagLast` -/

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
  have hy : y < diagLength n1 n2 offset := by
    simpa [inBounds_iff] using h'.append_right hl
  have hL : 0 < diagLength n1 n2 offset := by lia
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [toArray, diagLast, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  have e1 : flatIndex (P ++ [diagLength n1 n2 offset]) (jp ++ [y]) =
      flatIndex P jp * diagLength n1 n2 offset + y := flatIndex_append_singleton hl
  have e2 : flatIndex b.shape (jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]) =
      (flatIndex P jp * n1 + (y + (diagStart offset).1)) * n2 + (y + (diagStart offset).2) := by
    rw [hs]; exact flatIndex_append_pair hl
  have hdiv : (flatIndex P jp * diagLength n1 n2 offset + y) / diagLength n1 n2 offset =
      flatIndex P jp := by
    rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmod : (flatIndex P jp * diagLength n1 n2 offset + y) % diagLength n1 n2 offset = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  simp only [e1, e2, hdiv, hmod]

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
  have hP := isPermutation_diagPerm hi hj hij
  have hfl : ((List.range a.ndim).filter (fun m => m != i && m != j)).length = a.ndim - 2 := by
    have := hP.length_eq
    simp only [diagPerm, List.length_append, List.length_cons, List.length_nil] at this
    lia
  unfold diagonal?
  split
  · rename_i i' j' h1' h2'
    rw [h1] at h1'; rw [h2] at h2'
    cases h1'; cases h2'
    simp only [hij, ↓reduceDIte]
    split
    · rename_i hl
      have hj' : j = i + 1 := by lia
      subst hj'
      have hs : a.shape.length = i + 2 := hl.1.symm
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [shape_diagLast, diagOtherShape_last hs]
      · intro jo y hk
        have hn : a.ndim = i + 2 := hs
        have hsrc : diagSource a.shape.length i (i + 1) jo (y + (diagStart offset).1)
            (y + (diagStart offset).2) =
            jo ++ [y + (diagStart offset).1, y + (diagStart offset).2] := by
          have hjl : jo.length = i := by
            have := hk.length_eq; simp [hs] at this; lia
          rw [diagSource, hs, diagPerm_last, permuteSource_range (by simp [hjl])]
        rw [getElem_diagLast]
        exact getElem_congr hsrc.symm _
    · refine ⟨_, rfl, ?_, ?_⟩
      · rw [shape_diagLast, shape_permuteDims]
        congr 1
        have hfl' : ((List.range a.shape.length).filter (fun m => m != i && m != j)).length =
            a.shape.length - 2 := hfl
        simp only [permuteShape, diagPerm, List.map_append, ndim]
        rw [List.take_append_of_le_length (by simp [hfl']),
          List.take_of_length_le (by simp [hfl'])]
        rfl
      · intro jo y hk
        rw [getElem_diagLast, getElem_permuteDims]
        rfl
  · rename_i hne
    exact absurd h2 (hne i j h1)

theorem trace?_eq [Add α] [Zero α] (a : NDArray α) (offset axis1 axis2 : Int) :
    a.trace? offset axis1 axis2 = (a.diagonal? offset axis1 axis2).map fun d => d.sum (some [-1]) :=
  by rfl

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
  have h' := inBounds_pair_iff.1 (by simpa only [shape_diagMatrix] using h)
  rw [getElem_eq_toArray]
  simp only [toArray, diagMatrix, diagMatrixAux, Storage.toArray_ofFn2, Array.getElem_ofFn,
    Storage.get_eq']
  have hf : flatIndex (v.diagMatrix hv offset).shape [r, c] =
      r * (v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2) + c := by
    simp [flatIndex]
  have hm : 0 < v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2 := by lia
  have hdiv : (r * (v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2) + c) /
      (v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2) = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h'.2, Nat.add_zero]
  have hmod : (r * (v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2) + c) %
      (v.shape.getD 0 0 + (diagStart offset).1 + (diagStart offset).2) = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]
  simp only [shape_diagMatrix] at hf
  simp only [hf, hdiv, hmod]
  split
  · rw [getElem_eq_toArray]
    have hf : flatIndex v.shape [c - (diagStart offset).2] = c - (diagStart offset).2 := by
      rw [eq_singleton_of_length hv]; simp [flatIndex]
    simp only [toArray, hf]
  · rfl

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
  have h' := inBounds_pair_iff.1 (by simpa only [shape_outerWith] using h)
  rw [getElem_eq_toArray]
  simp only [toArray, outerWith, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  have hf : flatIndex (outerWith f a b).shape [i, j] = i * b.shape.size + j := by
    simp [flatIndex]
  have hm : 0 < b.shape.size := by lia
  simp only [shape_outerWith] at hf
  simp only [hf, Nat.mul_comm i, Nat.mul_add_div hm, Nat.div_eq_of_lt h'.2, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]

/-! ### `argwhere` -/

theorem size_positions (p : α → Bool) (a : NDArray α) :
    (Storage.positions p a.buf).size = (nonzeroIndicesBy p a).length := by
  rw [← Array.length_toList, toList_positions, nonzeroIndicesBy, List.length_map, List.length_map]
  rfl

@[simp] theorem shape_argwhereBy (p : α → Bool) (a : NDArray α) :
    (argwhereBy p a).shape = [(nonzeroIndicesBy p a).length, a.ndim] := by
  simp only [argwhereBy, size_positions]

/-- Row `r` of `argwhere` is the `r`-th multi-index, in row-major order, of an entry for which `p`
holds. -/
theorem getElem_argwhereBy (p : α → Bool) (a : NDArray α) (r d : Nat)
    (h : InBounds [r, d] (argwhereBy p a).shape) :
    (argwhereBy p a)[[r, d]] =
      ((nonzeroIndicesBy p a)[r]'(by
        exact (inBounds_pair_iff.1 (by simpa only [shape_argwhereBy] using h)).1)).getD d 0 := by
  have h' := inBounds_pair_iff.1 (by simpa only [shape_argwhereBy] using h)
  have hd : d < a.shape.length := h'.2
  have hn : 0 < a.ndim := by have := h'.2; lia
  have hr : r < (Storage.positions p a.buf).size := by rw [size_positions]; exact h'.1
  rw [getElem_eq_toArray]
  have hf : flatIndex (argwhereBy p a).shape [r, d] = r * a.ndim + d := by
    rw [shape_argwhereBy]; simp [flatIndex]
  simp only [hf]
  simp only [toArray, argwhereBy, Storage.toArray_ofFn2, Array.getElem_ofFn]
  simp only [Nat.mul_comm r, Nat.mul_add_div hn, Nat.div_eq_of_lt h'.2, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]
  have e : ((Storage.positions p a.buf).map fun k =>
      k / Shape.size (a.shape.drop (d + 1)) % a.shape.getD d 0) =
      ((nonzeroIndicesBy p a).map (·.getD d 0)).toArray := by
    apply Array.toList_inj.1
    rw [Array.toList_map, toList_positions, List.toList_toArray, nonzeroIndicesBy, List.map_map,
      List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx' := (List.mem_zipIdx' (List.mem_filter.1 hx).1).1
    have hx'' : x.2 < Shape.size a.shape := by
      have := a.size_toArray; simp only [toArray] at this; simpa [this] using hx'
    simp only [Function.comp, getD_unflattenIndex hd hx'']
  have e' := congrArg (·[r]?) e
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hr, Option.map_some,
    List.getElem?_toArray, List.getElem?_map] at e'
  rw [List.getElem?_eq_getElem (by rw [← size_positions]; exact hr), Option.map_some,
    Option.some.injEq] at e'
  rw [← e']
  congr 1
  · simp [ndim, List.getElem?_range hd]
  · simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hd]

end NDArray

end Numeric
