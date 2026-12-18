/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join
public import Numeric.NDArray.Elementwise
public import Numeric.Properties.NDArray.Elementwise

/-!
# Utility functions

The array API's `diff` and `broadcast_arrays`:

* `diffStep` takes the differences of consecutive entries along an axis once, `diffIter` `n` times,
  and `diff?` (`diffWith?` for another operation than the subtraction) adds NumPy's arguments:
  a possibly negative axis, and the arrays `prepend` and `append`;
* `broadcastArrays?` broadcasts a list of arrays to their common shape (`broadcastShapesList`).

`diffStep` and `diffWith?` are specifications: `diffStep` is an `ofFn`, and `diffWith?` always
concatenates `prepend`, `a` and `append`. Their code is in the twins `diffStepImpl`, which reads
the input slab by slab, and `diffWithImpl?`, which skips the concatenation when there is nothing
to concatenate, substituted by `@[csimp]` theorems. `diffIter`, `diff?` and `broadcastArrays?` are
compositions of specifications, exposed so that the kernel evaluates them. The other theorems are
in `Numeric.Properties.NDArray.Utility`.
-/

public section

universe u

namespace Numeric

open Shape

/-! ### Differences -/

/-! ### Common shape of several arrays -/

/-- The shape to which arrays of shapes `ss` broadcast together, if there is one: the shape `[]` for
no array. -/
@[expose] def broadcastShapesList : List Shape → Option Shape
  | [] => some []
  | s :: rest => (broadcastShapesList rest).bind (broadcastShapes s)

theorem broadcastsTo_of_broadcastShapesList : {ss : List Shape} → {r : Shape} →
    broadcastShapesList ss = some r → ∀ s ∈ ss, BroadcastsTo s r
  | [], _, _, _, hs => by simp at hs
  | s :: rest, r, h, t, ht => by
    simp only [broadcastShapesList] at h
    cases hr : broadcastShapesList rest with
    | none => simp [hr] at h
    | some r' =>
      simp only [hr, Option.bind_some] at h
      have hb := broadcastsTo_of_broadcastShapes h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hb.1
      · exact (broadcastsTo_of_broadcastShapesList hr t ht).trans hb.2

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### Differences -/

theorem diffStep_getD_lt {a : NDArray α} {ax : Nat} (hax : ax < a.shape.length) {j : List Nat}
    (hj : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1))) :
    j.getD ax 0 + 1 < a.shape[ax]'hax := by
  have := hj.getD_lt (k := ax) (by rw [List.length_set]; exact hax)
  simp only [List.getElem_set_self] at this
  lia

theorem diffStep_inBounds_succ {a : NDArray α} {ax : Nat} (hax : ax < a.shape.length) {j : List Nat}
    (hj : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1))) :
    InBounds (j.set ax (j.getD ax 0 + 1)) a.shape := by
  have := hj.set_set (k := ax) (n := a.shape[ax]'hax) (diffStep_getD_lt hax hj)
  simpa only [List.set_getElem_self] using this

theorem diffStep_inBounds {a : NDArray α} {ax : Nat} (hax : ax < a.shape.length) {j : List Nat}
    (hj : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1))) : InBounds j a.shape := by
  have hjl : j.length = a.shape.length := by rw [hj.length_eq, List.length_set]
  have := hj.set_set (k := ax) (x := j.getD ax 0) (n := a.shape[ax]'hax)
    (by have := diffStep_getD_lt hax hj; lia)
  simpa only [List.set_getElem_self, ← List.getElem_eq_getD (h := show ax < j.length by rw [hjl]; exact hax) 0]
    using this

/-- The differences of consecutive entries of `a` along the axis `ax`: the entry at `j` is
`f a[.., j[ax] + 1, ..] a[.., j[ax], ..]`, and the axis has one entry less (none if it had none).
This is NumPy's `f(a[1:], a[:-1])` along `ax`. This is the specification; the code is
`diffStepImpl` (`diffStep_eq_diffStepImpl`). -/
@[expose] noncomputable def diffStep (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : NDArray α :=
  ofFn (a.shape.set ax (a.shape[ax]'hax - 1)) fun j hj =>
    f (a[j.set ax (j.getD ax 0 + 1)]'(diffStep_inBounds_succ hax hj))
      (a[j]'(diffStep_inBounds hax hj))

/-- `diffStep`, computed slab by slab: each slab of the axes from `ax` on is a contiguous block of
the input. -/
@[specialize] def diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : NDArray α :=
  let L := a.shape[ax]'hax
  let B := Shape.size (a.shape.drop (ax + 1))
  let P := Shape.size (a.shape.take ax)
  have hsize : Storage.size a.buf = P * (L * B) := by
    rw [a.size_buf]; exact (size_take_mul_drop hax).symm
  { shape := a.shape.set ax (L - 1)
    buf := Storage.ofFn2 P ((L - 1) * B)
      (fun o ho => (⟨o * (L * B), fun _ hm => hsize ▸ Nat.mul_mul_add_add_lt_mul_mul ho hm⟩ :
        {p : Nat // ∀ m < (L - 1) * B, p + B + m < Storage.size a.buf}))
      (fun p m hm => f (Storage.get a.buf (p.1 + B + m) (p.2 m hm))
        (Storage.get a.buf (p.1 + m) (by have := p.2 m hm; lia)))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_set_of_lt hax] }

@[simp] theorem shape_diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) :
    (diffStepImpl f a ax hax).shape = a.shape.set ax (a.shape[ax]'hax - 1) := by
  rfl

theorem getElem_diffStepImpl (f : α → α → α) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length)
    (j : List Nat) (hj : InBounds j (diffStepImpl f a ax hax).shape) :
    (diffStepImpl f a ax hax)[j] =
      f (a[j.set ax (j.getD ax 0 + 1)]'(diffStep_inBounds_succ hax (by simpa using hj)))
        (a[j]'(diffStep_inBounds hax (by simpa using hj))) := by
  have hj' : InBounds j (a.shape.set ax (a.shape[ax]'hax - 1)) := hj
  have hax' : ax < a.shape.length := hax
  have hjl : j.length = a.shape.length := by rw [hj'.length_eq, List.length_set]
  have haxj : ax < j.length := by rw [hjl]; exact hax
  obtain ⟨-, hb⟩ := hj'.take_drop_of_set hax'
  have hx := diffStep_getD_lt hax hj'
  have hr := flatIndex_lt hb
  have hout : flatIndex (a.shape.set ax (a.shape[ax] - 1)) j =
      flatIndex (a.shape.take ax) (j.take ax) * ((a.shape[ax] - 1) *
        Shape.size (a.shape.drop (ax + 1))) + (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    conv => lhs; rw [← List.set_getElem_self haxj]
    rw [flatIndex_set_set hax' hjl, ← List.getElem_eq_getD (h := haxj) 0, Nat.add_assoc]
  have hsucc : flatIndex a.shape (j.set ax (j.getD ax 0 + 1)) =
      flatIndex (a.shape.take ax) (j.take ax) * (a.shape[ax] * Shape.size (a.shape.drop (ax + 1))) +
        Shape.size (a.shape.drop (ax + 1)) + (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    have := flatIndex_set_set hax' hjl (a.shape[ax]) (j.getD ax 0 + 1)
    simp only [List.set_getElem_self] at this
    rw [this, Nat.succ_mul]
    lia
  have hself : flatIndex a.shape j =
      flatIndex (a.shape.take ax) (j.take ax) * (a.shape[ax] * Shape.size (a.shape.drop (ax + 1))) +
        (j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
        flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1))) := by
    have := flatIndex_set_set hax' hjl (a.shape[ax]) (j.getD ax 0)
    simp only [List.set_getElem_self, ← List.getElem_eq_getD (h := haxj) 0] at this
    rw [this, ← List.getElem_eq_getD (h := haxj) 0, Nat.add_assoc]
  have hm : j.getD ax 0 * Shape.size (a.shape.drop (ax + 1)) +
      flatIndex (a.shape.drop (ax + 1)) (j.drop (ax + 1)) <
      (a.shape[ax] - 1) * Shape.size (a.shape.drop (ax + 1)) := by
    have : (j.getD ax 0 + 1) * Shape.size (a.shape.drop (ax + 1)) ≤
        (a.shape[ax] - 1) * Shape.size (a.shape.drop (ax + 1)) :=
      Nat.mul_le_mul_right _ (by lia)
    rw [Nat.succ_mul] at this
    lia
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := a)]
  simp only [toArray, diffStepImpl, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · apply getElem_congr_idx
    rw [hsucc, hout, Nat.mul_add_div_of_lt hm, Nat.mul_add_mod_of_lt hm]
  · apply getElem_congr_idx
    rw [hself, hout, Nat.mul_add_div_of_lt hm, Nat.mul_add_mod_of_lt hm]

/-- The code of `diffStep` computes `diffStep`. -/
@[csimp] theorem diffStep_eq_diffStepImpl : @diffStep = @diffStepImpl := by
  funext α _ f a ax hax
  apply NDArray.ext (by rw [shape_diffStepImpl]; rfl)
  intro j _ hj
  rw [getElem_diffStepImpl _ _ _ _ _ hj]
  exact getElem_ofFn ..

theorem length_shape_diffStep (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : (diffStep f a ax hax).shape.length = a.shape.length := by
  simp [diffStep]

/-- `n` steps of `diffStep` along the axis `ax`, as NumPy's `diff` with `n` applies
`f(a[1:], a[:-1])` `n` times. -/
@[expose, specialize] def diffIter (f : α → α → α) :
    (n : Nat) → (a : NDArray α) → (ax : Nat) → ax < a.shape.length → NDArray α
  | 0, a, _, _ => a
  | n + 1, a, ax, hax =>
    diffIter f n (diffStep f a ax hax) ax (by rw [length_shape_diffStep]; exact hax)

theorem broadcastsTo_nil (r : Shape) : BroadcastsTo [] r :=
  ⟨Nat.zero_le _, by simp⟩

/-- An array `prepend` or `append` of `diff` along the axis `ax` of `a`: a 0-dimensional array is
broadcast to the shape of `a` with one entry along `ax`, as NumPy does. -/
@[expose] def diffEdge (a : NDArray α) (ax : Nat) (b : NDArray α) : NDArray α :=
  if h : b.ndim = 0 then
    b.broadcastTo (a.shape.set ax 1) (by
      rw [List.length_eq_zero_iff.1 h]; exact broadcastsTo_nil _)
  else b

/-- The arrays that `diff` concatenates along its axis: `prepend`, `a`, `append`. -/
@[expose] def diffParts (a : NDArray α) (ax : Nat) (prepend append : Option (NDArray α)) : List (NDArray α) :=
  (prepend.map (diffEdge a ax)).toList ++ a :: (append.map (diffEdge a ax)).toList

theorem lt_ndim_concat {as : List (NDArray α)} {ax : Nat} (h : ConcatCompat (shapes as) ax) :
    ax < (concat as ax h).shape.length := by
  rw [shape_concat, concatShape, List.length_set]
  exact h.axis_lt

/-- Without `prepend` and `append`, `diff` concatenates `a` alone. -/
theorem concat_diffParts_none_none {a : NDArray α} {ax : Nat}
    (hc : ConcatCompat (shapes (diffParts a ax none none)) ax) :
    concat (diffParts a ax none none) ax hc = a := by
  have hax : ax < a.shape.length := hc.axis_lt
  have hs : a.shape.set ax (a.shape.getD ax 0) = a.shape := by
    rw [← List.getElem_eq_getD (h := hax), List.set_getElem_self]
  apply NDArray.ext (by simpa [concatShape, concatLengths, diffParts] using hs)
  intro j h₁ h₂
  have hjl : ax < j.length := by rw [h₂.length_eq]; exact hax
  have hj : j.getD ax 0 < a.shape.getD ax 0 := by
    have := h₂.getD_lt (k := ax) hax
    rwa [← List.getElem_eq_getD (h := hax)]
  have hloc : locate (concatLengths (shapes (diffParts a ax none none)) ax) (j.getD ax 0) =
      (0, j.getD ax 0) := by
    simp only [concatLengths, diffParts, Option.map_none, Option.toList_none, List.nil_append,
      List.map_cons, List.map_nil, locate, hj, ↓reduceIte]
  rw [getElem_concat]
  simp only [hloc]
  have hjs : j.set ax (j.getD ax 0) = j := by
    rw [← List.getElem_eq_getD (h := hjl), List.set_getElem_self]
  exact getElem_congr hjs _

/-- NumPy's `diff(a, n, axis, prepend, append)` for the operation `f` instead of the subtraction:
NumPy uses `f = (· - ·)` (`diff?`), and `!=` on booleans. With `n = 0` the result is `a`, as in
NumPy, whatever the other arguments. Otherwise `prepend` and `append` (0-dimensional ones are
broadcast to one entry along the axis) are concatenated with `a` along `axis` (possibly negative),
and `diffStep` is applied `n` times. Returns `none` where NumPy raises: for a 0-dimensional `a`, an
axis out of range, or arrays `prepend` and `append` that cannot be concatenated with `a`. This is
the specification; the code is `diffWithImpl?` (`diffWith?_eq_diffWithImpl?`). -/
@[expose] noncomputable def diffWith? (f : α → α → α) (a : NDArray α) (n : Nat := 1)
    (axis : Int := -1) (prepend append : Option (NDArray α) := none) : Option (NDArray α) :=
  if n = 0 then some a
  else
    match normalizeAxis a.ndim axis with
    | none => none
    | some ax =>
      if hc : ConcatCompat (shapes (diffParts a ax prepend append)) ax then
        some (diffIter f n (concat _ ax hc) ax (lt_ndim_concat hc))
      else none

/-- `diffWith?`, without the concatenation when there is no `prepend` and no `append`. -/
@[specialize] def diffWithImpl? (f : α → α → α) (a : NDArray α) (n : Nat := 1)
    (axis : Int := -1) (prepend append : Option (NDArray α) := none) : Option (NDArray α) :=
  if n = 0 then some a
  else
    match h : normalizeAxis a.ndim axis with
    | none => none
    | some ax =>
      if prepend.isNone && append.isNone then some (diffIter f n a ax (normalizeAxis_lt h))
      else if hc : ConcatCompat (shapes (diffParts a ax prepend append)) ax then
        some (diffIter f n (concat _ ax hc) ax (lt_ndim_concat hc))
      else none

/-- The code of `diffWith?` computes `diffWith?`. -/
@[csimp] theorem diffWith?_eq_diffWithImpl? : @diffWith? = @diffWithImpl? := by
  funext α _ f a n axis prepend append
  unfold diffWith? diffWithImpl?
  split
  · rfl
  split
  · split
    · rfl
    · simp_all
  · rename_i ax h₁
    symm
    split
    · simp_all
    · rename_i ax' h₂
      obtain rfl : ax' = ax := by rw [h₁] at h₂; exact (Option.some.inj h₂).symm
      by_cases hp : (prepend.isNone && append.isNone) = true
      · obtain ⟨rfl, rfl⟩ : prepend = none ∧ append = none := by
          simpa [Option.isNone_iff_eq_none] using hp
        have hc : ConcatCompat (shapes (diffParts a ax' none none)) ax' :=
          ⟨normalizeAxis_lt h₂, by simp⟩
        simp only [hc, ↓reduceDIte, Option.isNone_none, Bool.and_self, ↓reduceIte,
          Option.some.injEq]
        have key : ∀ (b : NDArray α), b = a → ∀ (p : ax' < b.shape.length)
            (p' : ax' < a.shape.length), diffIter f n b ax' p = diffIter f n a ax' p' := by
          intro b hb p p'
          subst hb
          rfl
        exact (key _ (concat_diffParts_none_none hc) _ _).symm
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]

/-- NumPy's `diff(a, n, axis, prepend, append)`: the `n`-th differences `a[i + 1] - a[i]` along
`axis` (`diffWith?`). Returns `none` where NumPy raises. NumPy uses `!=` instead of `-` on
booleans: use `diffWith? (· != ·)`. -/
@[expose, specialize] def diff? [Sub α] (a : NDArray α) (n : Nat := 1) (axis : Int := -1)
    (prepend append : Option (NDArray α) := none) : Option (NDArray α) :=
  diffWith? (· - ·) a n axis prepend append

/-- NumPy's `diff(a, n, axis, prepend, append)` (`diff?`). Panics where NumPy raises. -/
@[expose, specialize] def diff! [Sub α] (a : NDArray α) (n : Nat := 1) (axis : Int := -1)
    (prepend append : Option (NDArray α) := none) : NDArray α :=
  getOrPanic (diff? a n axis prepend append) "diff: invalid axis or arrays"

/-! ### Broadcasting several arrays -/

/-- Broadcasts each array of `as` to the shape `r`, their common shape. An array that already has
the shape `r` is returned as it is. -/
@[expose] def broadcastArrays (as : List (NDArray α)) (r : Shape)
    (h : broadcastShapesList (shapes as) = some r) : List (NDArray α) :=
  List.ofFn fun k : Fin as.length =>
    as[k].broadcastIfNeeded r
      (broadcastsTo_of_broadcastShapesList h _ (List.mem_map_of_mem (List.getElem_mem k.2)))

/-- NumPy's `broadcast_arrays(*as)`: the arrays `as` broadcast to their common shape, or `none` if
their shapes do not broadcast together. -/
@[expose] def broadcastArrays? (as : List (NDArray α)) : Option (List (NDArray α)) :=
  match h : broadcastShapesList (shapes as) with
  | some r => some (broadcastArrays as r h)
  | none => none

/-- NumPy's `broadcast_arrays(*as)` (`broadcastArrays?`). Panics if the shapes do not broadcast
together. -/
@[expose] def broadcastArrays! (as : List (NDArray α)) : List (NDArray α) :=
  getOrPanic (broadcastArrays? as) "broadcast_arrays: shapes do not broadcast together"

end NDArray

end Numeric
