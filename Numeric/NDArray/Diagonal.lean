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
or `ofFn`); their code, in `*Impl` twins substituted by `@[csimp]` theorems, reads the buffers
directly. `diagonalImpl?` reads a diagonal of the last two axes from `a` directly (`diagLast`), and
moves the two axes to the end otherwise (`diagPerm`).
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

theorem inBounds_pair_iff {r c m n : Nat} : InBounds [r, c] [m, n] ↔ r < m ∧ c < n := by
  simp [InBounds]

theorem inBounds_single_iff {r m : Nat} : InBounds [r] [m] ↔ r < m := by
  simp [InBounds]

/-- A valid multi-index of a shape with two axes is a pair of coordinates below their lengths. -/
theorem inBounds_pair {j : List Nat} {m n : Nat} (h : InBounds j [m, n]) :
    j = [j.getD 0 0, j.getD 1 0] ∧ j.getD 0 0 < m ∧ j.getD 1 0 < n := by
  match j, h with
  | [_, _], h => exact ⟨rfl, h.1, h.2.1⟩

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

theorem inBounds_diagLast {P : Shape} {n1 n2 : Nat} {offset : Int} {j : List Nat}
    (h : InBounds j (P ++ [diagLength n1 n2 offset])) :
    InBounds (j.take P.length ++ [j.getD P.length 0 + (diagStart offset).1,
      j.getD P.length 0 + (diagStart offset).2]) (P ++ [n1, n2]) := by
  obtain ⟨jp, y, rfl⟩ : ∃ jp y, j = jp ++ [y] := by
    rcases List.eq_nil_or_concat j with h0 | ⟨jp, y, h0⟩
    · subst h0; have := h.length_eq; simp at this
    · exact ⟨jp, y, by simpa using h0⟩
  have hl : jp.length = P.length := by have := h.length_eq; simp at this; lia
  have e : (jp ++ [y]).getD P.length 0 = y := by rw [← hl]; simp
  rw [List.take_left' hl, e]
  exact inBounds_diagLast_source h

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

theorem permuteSource_range {n : Nat} {x : List Nat} (hx : x.length = n) :
    NDArray.permuteSource (List.range n) n x = x := by
  apply List.ext_getElem (by simp [NDArray.permuteSource, hx])
  intro k h1 h2
  have hk : k < n := by simpa [NDArray.permuteSource] using h1
  simp [NDArray.permuteSource, List.idxOf_range hk, List.getD_eq_getElem?_getD,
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

theorem permuteShape_diagPerm (s : Shape) (i j : Nat) :
    NDArray.permuteShape s (diagPerm s.length i j) =
      diagOtherShape s i j ++ [s.getD i 0, s.getD j 0] := by
  simp [NDArray.permuteShape, diagPerm, diagOtherShape]

/-- The source of an entry of the diagonal is inside the array. -/
theorem inBounds_diagSource {s : Shape} {i j : Nat} (hi : i < s.length) (hj : j < s.length)
    (hij : i ≠ j) {offset : Int} {jo : List Nat} {y : Nat}
    (h : InBounds (jo ++ [y]) (diagOtherShape s i j ++
      [diagLength (s.getD i 0) (s.getD j 0) offset])) :
    InBounds (diagSource s.length i j jo (y + (diagStart offset).1) (y + (diagStart offset).2)) s :=
  NDArray.inBounds_permuteSource (isPermutation_diagPerm hi hj hij)
    (by rw [permuteShape_diagPerm]; exact inBounds_diagLast_source h)

theorem inBounds_diagSource_take {s : Shape} {i j : Nat} (hi : i < s.length) (hj : j < s.length)
    (hij : i ≠ j) {offset : Int} {x : List Nat}
    (h : InBounds x (diagOtherShape s i j ++ [diagLength (s.getD i 0) (s.getD j 0) offset])) :
    InBounds (diagSource s.length i j (x.take (diagOtherShape s i j).length)
      (x.getD (diagOtherShape s i j).length 0 + (diagStart offset).1)
      (x.getD (diagOtherShape s i j).length 0 + (diagStart offset).2)) s := by
  obtain ⟨jo, y, rfl⟩ : ∃ jo y, x = jo ++ [y] := by
    rcases List.eq_nil_or_concat x with h0 | ⟨jo, y, h0⟩
    · subst h0; have := h.length_eq; simp at this
    · exact ⟨jo, y, by simpa using h0⟩
  have hl : jo.length = (diagOtherShape s i j).length := by
    have := h.length_eq; simp at this; lia
  have e : (jo ++ [y]).getD (diagOtherShape s i j).length 0 = y := by rw [← hl]; simp
  rw [List.take_left' hl, e]
  exact inBounds_diagSource hi hj hij h

namespace NDArray

variable {α : Type u} [Storage α]

theorem flatIndex_append_pair' {P : Shape} {n1 n2 : Nat} {jp : List Nat} {x y : Nat}
    (hl : jp.length = P.length) :
    flatIndex (P ++ [n1, n2]) (jp ++ [x, y]) = (flatIndex P jp * n1 + x) * n2 + y := by
  have e1 : P ++ [n1, n2] = (P ++ [n1]) ++ [n2] := by simp
  have e2 : jp ++ [x, y] = (jp ++ [x]) ++ [y] := by simp
  rw [e1, e2, flatIndex_append_singleton (by simp [hl]), flatIndex_append_singleton hl]

/-- The diagonal at `offset` of the last two axes of `b`, whose shape is `P ++ [n1, n2]`: the entry
at `jp ++ [y]` is the entry of `b` at `jp ++ [y + r0, y + c0]` (`getElem_diagLast`). This is the
specification; the code is `diagLastImpl` (`diagLast_eq_diagLastImpl`). -/
@[expose] noncomputable def diagLast (b : NDArray α) (P : Shape) (n1 n2 : Nat)
    (hs : b.shape = P ++ [n1, n2]) (offset : Int) : NDArray α :=
  b.gather (P ++ [diagLength n1 n2 offset]) (fun j => j.take P.length ++
    [j.getD P.length 0 + (diagStart offset).1, j.getD P.length 0 + (diagStart offset).2])
    fun _ hj => hs ▸ inBounds_diagLast hj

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

theorem shape_diagLastImpl (b : NDArray α) (P : Shape) (n1 n2 : Nat)
    (hs : b.shape = P ++ [n1, n2]) (offset : Int) :
    (b.diagLastImpl P n1 n2 hs offset).shape = P ++ [diagLength n1 n2 offset] := by
  rfl

theorem getElem_diagLastImpl (b : NDArray α) (P : Shape) (n1 n2 : Nat) (hs : b.shape = P ++ [n1, n2])
    (offset : Int) (jp : List Nat) (y : Nat)
    (h : InBounds (jp ++ [y]) (b.diagLastImpl P n1 n2 hs offset).shape) :
    (b.diagLastImpl P n1 n2 hs offset)[jp ++ [y]] =
      b[jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]]'(hs ▸
        inBounds_diagLast_source (by rwa [shape_diagLastImpl] at h)) := by
  have h' : InBounds (jp ++ [y]) (P ++ [diagLength n1 n2 offset]) := by rwa [shape_diagLastImpl] at h
  have hl : jp.length = P.length := by
    have := h'.length_eq; simp at this; lia
  have hy : y < diagLength n1 n2 offset := by
    simpa [inBounds_iff] using h'.append_right hl
  have hL : 0 < diagLength n1 n2 offset := by lia
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [toArray, diagLastImpl, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  have e1 : flatIndex (P ++ [diagLength n1 n2 offset]) (jp ++ [y]) =
      flatIndex P jp * diagLength n1 n2 offset + y := flatIndex_append_singleton hl
  have e2 : flatIndex b.shape (jp ++ [y + (diagStart offset).1, y + (diagStart offset).2]) =
      (flatIndex P jp * n1 + (y + (diagStart offset).1)) * n2 + (y + (diagStart offset).2) := by
    rw [hs]; exact flatIndex_append_pair' hl
  have hdiv : (flatIndex P jp * diagLength n1 n2 offset + y) / diagLength n1 n2 offset =
      flatIndex P jp := by
    rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmod : (flatIndex P jp * diagLength n1 n2 offset + y) % diagLength n1 n2 offset = y := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  simp only [e1, e2, hdiv, hmod]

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

/-- The shape and the entries of `diagonalImpl?`. -/
theorem diagonalImpl?_spec (a : NDArray α) {offset axis1 axis2 : Int} {i j : Nat}
    (h1 : normalizeAxis a.ndim axis1 = some i) (h2 : normalizeAxis a.ndim axis2 = some j)
    (hij : i ≠ j) :
    ∃ d, a.diagonalImpl? offset axis1 axis2 = some d ∧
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
  unfold diagonalImpl?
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

theorem diagMatrixAux_lt {n r0 c0 r c : Nat} (hr : r < n + r0 + c0) (hc : c < n + r0 + c0)
    (h0 : r0 = 0 ∨ c0 = 0) (h : r0 ≤ r ∧ c0 ≤ c ∧ r - r0 = c - c0) : c - c0 < n := by
  lia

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

theorem shape_diagMatrixAuxImpl [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n]) (r0 c0 : Nat)
    (h0 : r0 = 0 ∨ c0 = 0) : (v.diagMatrixAuxImpl n hs r0 c0 h0).shape = [n + r0 + c0, n + r0 + c0] := by
  rfl

theorem getElem_diagMatrixAuxImpl [Zero α] (v : NDArray α) (n : Nat) (hs : v.shape = [n])
    (r0 c0 : Nat) (h0 : r0 = 0 ∨ c0 = 0) (r c : Nat)
    (h : InBounds [r, c] (v.diagMatrixAuxImpl n hs r0 c0 h0).shape) :
    (v.diagMatrixAuxImpl n hs r0 c0 h0)[[r, c]] =
      if hd : r0 ≤ r ∧ c0 ≤ c ∧ r - r0 = c - c0 then
        v[[c - c0]]'(by
          rw [hs]
          have h' := inBounds_pair_iff.1 (by rwa [shape_diagMatrixAuxImpl] at h)
          exact inBounds_single_iff.2 (diagMatrixAux_lt h'.1 h'.2 h0 hd))
      else 0 := by
  have h' := inBounds_pair_iff.1 (by rwa [shape_diagMatrixAuxImpl] at h)
  rw [getElem_eq_toArray]
  simp only [toArray, diagMatrixAuxImpl, Storage.toArray_ofFn2, Array.getElem_ofFn,
    Storage.get_eq']
  have hf : flatIndex [n + r0 + c0, n + r0 + c0] [r, c] = r * (n + r0 + c0) + c := by
    simp [flatIndex]
  have hm : 0 < n + r0 + c0 := by lia
  have hdiv : (r * (n + r0 + c0) + c) / (n + r0 + c0) = r := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt h'.2, Nat.add_zero]
  have hmod : (r * (n + r0 + c0) + c) % (n + r0 + c0) = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]
  simp only [hf, hdiv, hmod]
  split
  · rw [getElem_eq_toArray]
    have hf : flatIndex v.shape [c - c0] = c - c0 := by
      rw [hs]; simp [flatIndex]
    simp only [toArray, hf]
  · rfl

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

/-- The code of `outerWith`: the buffer is built row by row. -/
@[specialize] def outerWithImpl {β : Type v} {γ : Type w} [Storage β] [Storage γ] (f : α → β → γ)
    (a : NDArray α) (b : NDArray β) : NDArray γ :=
  ⟨[a.shape.size, b.shape.size],
    Storage.ofFn2 a.shape.size b.shape.size
      (fun i hi => Storage.get a.buf i (by rw [a.size_buf]; exact hi))
      (fun x j hj => f x (Storage.get b.buf j (by rw [b.size_buf]; exact hj))),
    by rw [Storage.size_ofFn2']; simp [size_cons]⟩

theorem shape_outerWithImpl {β : Type v} {γ : Type w} [Storage β] [Storage γ] (f : α → β → γ)
    (a : NDArray α) (b : NDArray β) : (outerWithImpl f a b).shape = [a.shape.size, b.shape.size] := by
  rfl

theorem getElem_outerWithImpl {β : Type v} {γ : Type w} [Storage β] [Storage γ]
    (f : α → β → γ) (a : NDArray α) (b : NDArray β) (i j : Nat)
    (h : InBounds [i, j] (outerWithImpl f a b).shape) :
    (outerWithImpl f a b)[[i, j]] =
      f (a.toArray[i]'(by
          have := inBounds_pair_iff.1 (by rwa [shape_outerWithImpl] at h)
          simpa using this.1))
        (b.toArray[j]'(by
          have := inBounds_pair_iff.1 (by rwa [shape_outerWithImpl] at h)
          simpa using this.2)) := by
  have h' := inBounds_pair_iff.1 (by rwa [shape_outerWithImpl] at h)
  rw [getElem_eq_toArray]
  simp only [toArray, outerWithImpl, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  have hf : flatIndex [a.shape.size, b.shape.size] [i, j] = i * b.shape.size + j := by
    simp [flatIndex]
  have hm : 0 < b.shape.size := by lia
  simp only [hf, Nat.mul_comm i, Nat.mul_add_div hm, Nat.div_eq_of_lt h'.2, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt h'.2]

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

theorem size_positions (p : α → Bool) (a : NDArray α) :
    (Storage.positions p a.buf).size = (nonzeroIndicesBy p a).length := by
  rw [← Array.length_toList, toList_positions, nonzeroIndicesBy, List.length_map, List.length_map]
  rfl

/-- The multi-indices of the entries of `a` for which `p` holds, in row-major order, as the rows of
a matrix with `a.ndim` columns (`getElem_argwhereBy`). This is the specification; the code is
`argwhereByImpl` (`argwhereBy_eq_argwhereByImpl`). -/
@[expose] noncomputable def argwhereBy (p : α → Bool) (a : NDArray α) : NDArray Nat :=
  ofFn [(nonzeroIndicesBy p a).length, a.ndim] fun j hj =>
    ((nonzeroIndicesBy p a)[j.getD 0 0]'(inBounds_pair hj).2.1).getD (j.getD 1 0) 0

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

theorem shape_argwhereByImpl (p : α → Bool) (a : NDArray α) :
    (argwhereByImpl p a).shape = [(nonzeroIndicesBy p a).length, a.ndim] := by
  simp only [argwhereByImpl, size_positions]

theorem getElem_argwhereByImpl (p : α → Bool) (a : NDArray α) (r d : Nat)
    (h : InBounds [r, d] (argwhereByImpl p a).shape) :
    (argwhereByImpl p a)[[r, d]] =
      ((nonzeroIndicesBy p a)[r]'(by
        exact (inBounds_pair_iff.1 (by rwa [shape_argwhereByImpl] at h)).1)).getD d 0 := by
  have h' := inBounds_pair_iff.1 (by rwa [shape_argwhereByImpl] at h)
  have hd : d < a.shape.length := h'.2
  have hn : 0 < a.ndim := by have := h'.2; lia
  have hr : r < (Storage.positions p a.buf).size := by rw [size_positions]; exact h'.1
  rw [getElem_eq_toArray]
  have hf : flatIndex (argwhereByImpl p a).shape [r, d] = r * a.ndim + d := by
    rw [shape_argwhereByImpl]; simp [flatIndex]
  simp only [hf]
  simp only [toArray, argwhereByImpl, Storage.toArray_ofFn2, Array.getElem_ofFn]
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
