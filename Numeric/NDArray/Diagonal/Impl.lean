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
computed once. `diagonalImpl?` is an affine gather (`gatherCert`), whose rows are the diagonals,
of stride the sum of the strides of the two axes (`diagStrides`, `diagOffset`).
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

/-- The strides of the diagonal of the axes `i` and `j` in the buffer of an array of shape `s`: the
row-major strides of the other axes in order, then the sum of the strides of `i` and `j`. -/
def diagStrides (s : Shape) (i j : Nat) : List Int :=
  ((List.range s.length).filter fun m => m != i && m != j).map (fun m => (cstrides s).getD m 0) ++
    [(cstrides s).getD i 0 + (cstrides s).getD j 0]

/-- The position, in the buffer of an array of shape `s`, of the first entry of the diagonal at
`offset` of the axes `i` and `j`. -/
def diagOffset (s : Shape) (i j : Nat) (offset : Int) : Int :=
  ((diagStart offset).1 : Int) * (cstrides s).getD i 0 +
    ((diagStart offset).2 : Int) * (cstrides s).getD j 0

theorem length_diagStrides (s : Shape) (i j : Nat) (offset : Int) :
    (diagStrides s i j).length =
      (diagOtherShape s i j ++ [diagLength (s.getD i 0) (s.getD j 0) offset]).length := by
  simp [diagStrides, diagOtherShape]

/-- The affine certificate of the diagonals: the source of entry `jo ++ [y]` of the diagonal is at
`diagOffset + dot (jo ++ [y]) diagStrides` in the buffer. -/
theorem flatIndex_diagSource {s : Shape} {i j : Nat} (hi : i < s.length) (hj : j < s.length)
    (hij : i ≠ j) {offset : Int} {x : List Nat}
    (hx : InBounds x (diagOtherShape s i j ++ [diagLength (s.getD i 0) (s.getD j 0) offset])) :
    (flatIndex s (diagSource s.length i j (x.take (diagOtherShape s i j).length)
      (x.getD (diagOtherShape s i j).length 0 + (diagStart offset).1)
      (x.getD (diagOtherShape s i j).length 0 + (diagStart offset).2)) : Int) =
      diagOffset s i j offset + dot x (diagStrides s i j) := by
  obtain ⟨jo, y, rfl⟩ : ∃ jo y, x = jo ++ [y] := by
    rcases List.eq_nil_or_concat x with h0 | ⟨jo, y, h0⟩
    · subst h0; have := hx.length_eq; simp at this
    · exact ⟨jo, y, by simpa using h0⟩
  have hl : jo.length = (diagOtherShape s i j).length := by
    have := hx.length_eq; simp at this; lia
  have hP := isPermutation_diagPerm hi hj hij
  have hfl : ((List.range s.length).filter (fun m => m != i && m != j)).length =
      (diagOtherShape s i j).length := by simp [diagOtherShape]
  rw [List.take_left' hl, List.getD_eq_getElem?_getD, List.getElem?_append_right (by lia), ← hl,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, diagSource, flatIndex_eq_dot,
    dot_permuteSource hP (by simp; have := hP.length_eq; simp [diagPerm] at this; lia) _
      (length_cstrides s)]
  simp only [diagPerm, List.map_append, List.map_cons, List.map_nil, diagStrides, diagOffset]
  rw [dot_append (by simp; lia), dot_append (by simp; lia)]
  simp only [dot_cons_cons, dot_nil_left, Int.add_zero]
  generalize (cstrides s).getD i 0 = ci
  generalize (cstrides s).getD j 0 = cj
  generalize dot jo _ = d
  push_cast
  simp only [Int.add_mul, Int.mul_add]
  lia

/-- The code of `diagonal?`: an affine gather (`gatherCert`), whose rows are the diagonals, of stride
the sum of the strides of the two axes, the other axes giving the start of each row. -/
def diagonalImpl? (a : NDArray α) (offset : Int := 0) (axis1 : Int := 0) (axis2 : Int := 1) :
    Option (NDArray α) :=
  match h1 : normalizeAxis a.ndim axis1, h2 : normalizeAxis a.ndim axis2 with
  | some i, some j =>
    if hij : i = j then none
    else
      some (a.gatherCert (diagOtherShape a.shape i j ++
          [diagLength (a.shape.getD i 0) (a.shape.getD j 0) offset])
        (fun x => diagSource a.shape.length i j (x.take (diagOtherShape a.shape i j).length)
          (x.getD (diagOtherShape a.shape i j).length 0 + (diagStart offset).1)
          (x.getD (diagOtherShape a.shape i j).length 0 + (diagStart offset).2))
        (fun _ hx => inBounds_diagSource_take (normalizeAxis_lt h1) (normalizeAxis_lt h2) hij hx)
        (diagOffset a.shape i j offset) (diagStrides a.shape i j)
        (length_diagStrides a.shape i j offset)
        (fun _ hx => flatIndex_diagSource (normalizeAxis_lt h1) (normalizeAxis_lt h2) hij hx))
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
