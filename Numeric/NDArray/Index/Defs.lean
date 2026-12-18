/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine

/-!
# Resolved basic indices

A basic index (`Numeric.NDArray.Index`) resolves to a list of `AxisSel`, one step per axis: a
position, a range of positions, or a new axis of length `1`. This module defines what a resolved
index selects, `AxisSel.outShape` and `AxisSel.source`, which the specifications of
`Numeric.NDArray.Index` read, and its affine index map `AxisSel.affine`, which their code
(`Numeric.NDArray.Index.Impl`) reads.
-/

public section

namespace Numeric

/-- One step of a resolved basic index. -/
inductive AxisSel where
  /-- Select position `i` of the next input axis, which does not appear in the output. -/
  | index (i : Nat)
  /-- Select positions `start + k * step`, for `k < len`, of the next input axis. -/
  | range (start step : Int) (len : Nat)
  /-- Insert an output axis of length `1`. -/
  | newaxis
deriving Repr, Inhabited

/-- A resolved index selects positions inside the shape `s`. -/
@[expose] def AxisSel.Valid : List AxisSel → Shape → Prop
  | [], [] => True
  | .index i :: ops, n :: s => i < n ∧ Valid ops s
  | .range start step len :: ops, n :: s =>
    (∀ k < len, 0 ≤ start + k * step ∧ start + k * step < n) ∧ Valid ops s
  | .newaxis :: ops, s => Valid ops s
  | _, _ => False

/-- The shape selected by a resolved index. -/
@[expose] def AxisSel.outShape : List AxisSel → Shape
  | [] => []
  | .index _ :: ops => outShape ops
  | .range _ _ len :: ops => len :: outShape ops
  | .newaxis :: ops => 1 :: outShape ops

/-- The multi-index of the input at the multi-index `j` of the output. -/
@[expose] def AxisSel.source : List AxisSel → List Nat → List Nat
  | [], _ => []
  | .index i :: ops, j => i :: source ops j
  | .range start step _ :: ops, j :: js => (start + j * step).toNat :: source ops js
  | .newaxis :: ops, _ :: js => source ops js
  | _, _ => []

theorem AxisSel.inBounds_source : {ops : List AxisSel} → {s : Shape} → {j : List Nat} →
    Valid ops s → InBounds j (outShape ops) → InBounds (source ops j) s
  | [], [], [], _, _ => trivial
  | .index i :: ops, n :: s, j, hv, hj => ⟨hv.1, inBounds_source (ops := ops) (s := s) (j := j) hv.2 hj⟩
  | .range start step len :: ops, n :: s, j :: js, hv, hj => by
    refine ⟨?_, inBounds_source (ops := ops) (s := s) (j := js) hv.2 hj.2⟩
    have := hv.1 j hj.1
    show (start + (j : Int) * step).toNat < n
    lia
  | .newaxis :: ops, s, _ :: js, hv, hj => inBounds_source (ops := ops) (s := s) (j := js) hv hj.2
  | [], [], _ :: _, _, hj => by simp [outShape] at hj
  | [], _ :: _, _, hv, _ => by simp [Valid] at hv
  | .index _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, _ :: _, [], _, hj => by simp [outShape] at hj
  | .newaxis :: _, _, [], _, hj => by simp [outShape] at hj

/-- The offset and the strides of the affine index map of a resolved index, for the row-major
strides `cs` of the input. -/
@[expose] def AxisSel.affine : List AxisSel → List Int → Int × List Int
  | [], _ => (0, [])
  | .index i :: ops, c :: cs => ((i : Int) * c + (affine ops cs).1, (affine ops cs).2)
  | .range start step _ :: ops, c :: cs =>
    (start * c + (affine ops cs).1, step * c :: (affine ops cs).2)
  | .newaxis :: ops, cs => ((affine ops cs).1, 0 :: (affine ops cs).2)
  | _, _ => (0, [])

theorem AxisSel.length_affine : {ops : List AxisSel} → {s : Shape} → {cs : List Int} →
    Valid ops s → cs.length = s.length → (affine ops cs).2.length = (outShape ops).length
  | [], [], [], _, _ => rfl
  | .index _ :: ops, _ :: s, _ :: cs, hv, hl =>
    length_affine (ops := ops) (s := s) (cs := cs) hv.2 (by simpa using hl)
  | .range _ _ _ :: ops, _ :: s, _ :: cs, hv, hl => by
    simp only [affine, outShape, List.length_cons]
    rw [length_affine (ops := ops) (s := s) (cs := cs) hv.2 (by simpa using hl)]
  | .newaxis :: ops, s, cs, hv, hl => by
    simp only [affine, outShape, List.length_cons]
    rw [length_affine (ops := ops) (s := s) (cs := cs) hv hl]
  | [], [], _ :: _, _, hl => by simp at hl
  | [], _ :: _, _, hv, _ => by simp [Valid] at hv
  | .index _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], _, hv, _ => by simp [Valid] at hv
  | .index _ :: _, _ :: _, [], _, hl => by simp at hl
  | .range _ _ _ :: _, _ :: _, [], _, hl => by simp at hl

/-- The affine certificate of a resolved index. -/
theorem AxisSel.dot_source : {ops : List AxisSel} → {s : Shape} → {j : List Nat} → {cs : List Int} →
    Valid ops s → InBounds j (outShape ops) → cs.length = s.length →
    dot (source ops j) cs = (affine ops cs).1 + dot j (affine ops cs).2
  | [], [], [], [], _, _, _ => by simp [source, affine]
  | .index i :: ops, _ :: s, j, c :: cs, hv, hj, hl => by
    simp only [source, affine, dot_cons_cons]
    rw [dot_source (ops := ops) (s := s) (j := j) (cs := cs) hv.2 hj (by simpa using hl)]
    lia
  | .range start step len :: ops, _ :: s, x :: js, c :: cs, hv, hj, hl => by
    simp only [source, affine, dot_cons_cons]
    rw [dot_source (ops := ops) (s := s) (j := js) (cs := cs) hv.2 hj.2 (by simpa using hl)]
    have hpos := (hv.1 x hj.1).1
    rw [Int.toNat_of_nonneg hpos, Int.add_mul, Int.mul_assoc]
    lia
  | .newaxis :: ops, s, x :: js, cs, hv, hj, hl => by
    simp only [source, affine, dot_cons_cons, Int.mul_zero, Int.zero_add]
    exact dot_source (ops := ops) (s := s) (j := js) (cs := cs) hv hj.2 hl
  | [], [], _ :: _, _, _, hj, _ => by simp [outShape] at hj
  | [], [], [], _ :: _, _, _, hl => by simp at hl
  | [], _ :: _, _, _, hv, _, _ => by simp [Valid] at hv
  | .index _ :: _, [], _, _, hv, _, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], _, _, hv, _, _ => by simp [Valid] at hv
  | .index _ :: _, _ :: _, _, [], _, _, hl => by simp at hl
  | .range _ _ _ :: _, _ :: _, _, [], _, _, hl => by simp at hl
  | .range _ _ _ :: _, _ :: _, [], _ :: _, _, hj, _ => by simp [outShape] at hj
  | .newaxis :: _, _, [], _, _, hj, _ => by simp [outShape] at hj

/-- Whether a resolved index selects every entry in place: full slices only. -/
@[expose] def AxisSel.isIdentity : List AxisSel → Shape → Bool
  | [], [] => true
  | .range start step len :: ops, n :: s =>
    start == 0 && step == 1 && len == n && AxisSel.isIdentity ops s
  | _, _ => false

theorem AxisSel.outShape_of_isIdentity : {ops : List AxisSel} → {s : Shape} → isIdentity ops s = true →
    outShape ops = s
  | [], [], _ => rfl
  | .range start step len :: ops, n :: s, h => by
    simp only [isIdentity, Bool.and_eq_true, beq_iff_eq] at h
    rw [outShape, h.1.2, outShape_of_isIdentity h.2]
  | [], _ :: _, h | .index _ :: _, _, h | .newaxis :: _, _, h | .range _ _ _ :: _, [], h => by
    simp [isIdentity] at h

theorem AxisSel.source_of_isIdentity : {ops : List AxisSel} → {s : Shape} → isIdentity ops s = true →
    {j : List Nat} → j.length = s.length → source ops j = j
  | [], [], _, [], _ => rfl
  | .range start step len :: ops, n :: s, h, x :: js, hj => by
    simp only [isIdentity, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hj
    rw [source, h.1.1.1, h.1.1.2, source_of_isIdentity h.2 hj]
    simp
  | [], _ :: _, h, _, _ | .index _ :: _, _, h, _, _ | .newaxis :: _, _, h, _, _
  | .range _ _ _ :: _, [], h, _, _ => by simp [isIdentity] at h
  | [], [], _, _ :: _, hj | .range _ _ _ :: _, _ :: _, _, [], hj => by simp at hj

/-! ### Dropping the new axes

An index with new axes selects the entries that it selects without them, in the same order: the
new axes have length `1`. Its code (`indexImpl`) selects without them (`AxisSel.dropNew`), so that
the rows it copies are not cut into rows of one entry by a trailing new axis (`a[..., None]`), then
reshapes. `AxisSel.dropNewIdx` is the multi-index without the coordinates of the new axes. -/

/-- A resolved index without its new axes. -/
@[expose] def AxisSel.dropNew : List AxisSel → List AxisSel
  | [] => []
  | .index i :: ops => .index i :: dropNew ops
  | .range start step len :: ops => .range start step len :: dropNew ops
  | .newaxis :: ops => dropNew ops

/-- A multi-index of the selection of `ops`, without its coordinates along the new axes: a
multi-index of the selection of `dropNew ops`. -/
@[expose] def AxisSel.dropNewIdx : List AxisSel → List Nat → List Nat
  | [], _ => []
  | .index _ :: ops, j => dropNewIdx ops j
  | .range _ _ _ :: ops, x :: js => x :: dropNewIdx ops js
  | .newaxis :: ops, _ :: js => dropNewIdx ops js
  | _, _ => []

theorem AxisSel.valid_dropNew : {ops : List AxisSel} → {s : Shape} → Valid ops s →
    Valid (dropNew ops) s
  | [], [], _ => trivial
  | .index _ :: ops, _ :: s, hv => ⟨hv.1, valid_dropNew (ops := ops) (s := s) hv.2⟩
  | .range _ _ _ :: ops, _ :: s, hv => ⟨hv.1, valid_dropNew (ops := ops) (s := s) hv.2⟩
  | .newaxis :: ops, s, hv => valid_dropNew (ops := ops) (s := s) hv
  | [], _ :: _, hv | .index _ :: _, [], hv | .range _ _ _ :: _, [], hv => by simp [Valid] at hv

theorem AxisSel.size_outShape_dropNew : (ops : List AxisSel) →
    Shape.size (outShape (dropNew ops)) = Shape.size (outShape ops)
  | [] => rfl
  | .index _ :: ops => size_outShape_dropNew ops
  | .range _ _ len :: ops => by
    simp only [dropNew, outShape, Shape.size_cons, size_outShape_dropNew ops]
  | .newaxis :: ops => by
    simp only [dropNew, outShape, Shape.size_cons, Nat.one_mul, size_outShape_dropNew ops]

theorem AxisSel.inBounds_dropNewIdx : {ops : List AxisSel} → {j : List Nat} →
    InBounds j (outShape ops) → InBounds (dropNewIdx ops j) (outShape (dropNew ops))
  | [], _, _ => by show InBounds [] []; trivial
  | .index _ :: ops, j, hj => inBounds_dropNewIdx (ops := ops) (j := j) hj
  | .range _ _ _ :: ops, _ :: js, hj => ⟨hj.1, inBounds_dropNewIdx (ops := ops) (j := js) hj.2⟩
  | .newaxis :: ops, _ :: js, hj => inBounds_dropNewIdx (ops := ops) (j := js) hj.2
  | .range _ _ _ :: _, [], hj | .newaxis :: _, [], hj => by simp [outShape] at hj

theorem AxisSel.flatIndex_dropNewIdx : {ops : List AxisSel} → {j : List Nat} →
    InBounds j (outShape ops) →
      Shape.flatIndex (outShape (dropNew ops)) (dropNewIdx ops j) = Shape.flatIndex (outShape ops) j
  | [], j, hj => by
    have : j = [] := List.length_eq_zero_iff.1 hj.length_eq
    subst this; rfl
  | .index _ :: ops, j, hj => flatIndex_dropNewIdx (ops := ops) (j := j) hj
  | .range _ _ _ :: ops, _ :: js, hj => by
    simp only [dropNew, dropNewIdx, outShape, Shape.flatIndex_cons_cons, size_outShape_dropNew,
      flatIndex_dropNewIdx (ops := ops) (j := js) hj.2]
  | .newaxis :: ops, x :: js, hj => by
    have hx : x = 0 := by have := hj.1; lia
    subst hx
    simp only [dropNew, dropNewIdx, outShape, Shape.flatIndex_cons_cons, Nat.zero_mul,
      Nat.zero_add, flatIndex_dropNewIdx (ops := ops) (j := js) hj.2]
  | .range _ _ _ :: _, [], hj | .newaxis :: _, [], hj => by simp [outShape] at hj

theorem AxisSel.source_dropNewIdx : {ops : List AxisSel} → {j : List Nat} →
    InBounds j (outShape ops) → source (dropNew ops) (dropNewIdx ops j) = source ops j
  | [], _, _ => rfl
  | .index _ :: ops, j, hj => by
    simp only [dropNew, dropNewIdx, source, source_dropNewIdx (ops := ops) (j := j) hj]
  | .range _ _ _ :: ops, _ :: js, hj => by
    simp only [dropNew, dropNewIdx, source, source_dropNewIdx (ops := ops) (j := js) hj.2]
  | .newaxis :: ops, _ :: js, hj => by
    simp only [dropNew, dropNewIdx, source, source_dropNewIdx (ops := ops) (j := js) hj.2]
  | .range _ _ _ :: _, [], hj | .newaxis :: _, [], hj => by simp [outShape] at hj

/-- The number of input axes that a resolved index consumes. -/
@[expose] def AxisSel.consumed : AxisSel → Nat
  | .index _ => 1
  | .range _ _ _ => 1
  | .newaxis => 0

end Numeric
