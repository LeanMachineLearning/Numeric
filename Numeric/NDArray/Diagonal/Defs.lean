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
# Index maps of the diagonals

The definitions that the specifications of `Numeric.NDArray.Diagonal` and their code
(`Numeric.NDArray.Diagonal.Impl`) share, with their lemmas: the start and the length of a diagonal
(`diagStart`, `diagLength`), the permutation that moves two axes to the end (`diagPerm`), and the
source multi-index of an entry of a diagonal (`diagSource`, `diagOtherShape`).
-/

@[expose] public section

universe u v w

namespace Numeric

open Shape

/-! ### Diagonals -/

/-- The first entry of the diagonal at `offset`: row `r0`, column `c0`. -/
def diagStart (offset : Int) : Nat × Nat :=
  if 0 ≤ offset then (0, offset.toNat) else ((-offset).toNat, 0)

/-- The number of entries of the diagonal at `offset` of an `n1 × n2` matrix. -/
def diagLength (n1 n2 : Nat) (offset : Int) : Nat :=
  min (n1 - (diagStart offset).1) (n2 - (diagStart offset).2)

theorem diagStart_zero (offset : Int) : (diagStart offset).1 = 0 ∨ (diagStart offset).2 = 0 := by
  unfold diagStart; split <;> simp

theorem lt_of_lt_diagLength {n1 n2 : Nat} {offset : Int} {y : Nat}
    (hy : y < diagLength n1 n2 offset) :
    y + (diagStart offset).1 < n1 ∧ y + (diagStart offset).2 < n2 := by
  unfold diagLength at hy
  constructor <;> lia

/-- The permutation that moves the axes `i` and `j` to the end, the others keeping their order. -/
def diagPerm (n i j : Nat) : List Nat :=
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
def diagSource (n i j : Nat) (jo : List Nat) (p q : Nat) : List Nat :=
  NDArray.permuteSource (diagPerm n i j) n (jo ++ [p, q])

/-- The lengths of the axes of `s` other than `i` and `j`, in order. -/
def diagOtherShape (s : Shape) (i j : Nat) : Shape :=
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

theorem diagMatrixAux_lt {n r0 c0 r c : Nat} (hr : r < n + r0 + c0) (hc : c < n + r0 + c0)
    (h0 : r0 = 0 ∨ c0 = 0) (h : r0 ≤ r ∧ c0 ≤ c ∧ r - r0 = c - c0) : c - c0 < n := by
  lia

end NDArray

end Numeric
