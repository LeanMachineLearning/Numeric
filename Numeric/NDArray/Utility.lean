/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
public import Numeric.Spec.NDArray.Join
public import Numeric.NDArray.Elementwise
public import Numeric.Spec.NDArray.Elementwise

/-!
# Utility functions

The array API's `diff` and `broadcast_arrays`:

* `diffStep` takes the differences of consecutive entries along an axis once, `diffIter` `n` times,
  and `diff?` (`diffWith?` for another operation than the subtraction) adds NumPy's arguments:
  a possibly negative axis, and the arrays `prepend` and `append`;
* `broadcastArrays?` broadcasts a list of arrays to their common shape (`broadcastShapesList`).

The specifications are in `Numeric.Spec.NDArray.Utility`.
-/

public section

universe u

namespace Numeric

open Shape

/-! ### Differences -/

/-- The positions read by `diffStep` are in the buffer: the entry `m` of the slab `o` of the result
reads the positions `o * (L * B) + m` and `o * (L * B) + B + m` of the input. -/
theorem diff_bound {P L B o m : Nat} (ho : o < P) (hm : m < (L - 1) * B) :
    o * (L * B) + B + m < P * (L * B) := by
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hm
    · exact h
  have h1 : (L - 1) * B + B = L * B := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
  have h2 : o * (L * B) + L * B ≤ P * (L * B) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ho
  lia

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

/-- The differences of consecutive entries of `a` along the axis `ax`: the entry at position `i`
along `ax` is `f a[.., i + 1, ..] a[.., i, ..]`, and the axis has one entry less (none if it had
none). This is NumPy's `f(a[1:], a[:-1])` along `ax`, computed slab by slab: each slab of the axes
from `ax` on is a contiguous block of the input. -/
@[specialize] def diffStep (f : α → α → α) (a : NDArray α) (ax : Nat) (hax : ax < a.shape.length) :
    NDArray α :=
  let L := a.shape[ax]'hax
  let B := Shape.size (a.shape.drop (ax + 1))
  let P := Shape.size (a.shape.take ax)
  have hsize : Storage.size a.buf = P * (L * B) := by
    rw [a.size_buf]; exact (size_take_mul_drop hax).symm
  { shape := a.shape.set ax (L - 1)
    buf := Storage.ofFn2 P ((L - 1) * B)
      (fun o ho => (⟨o * (L * B), fun _ hm => hsize ▸ diff_bound ho hm⟩ :
        {p : Nat // ∀ m < (L - 1) * B, p + B + m < Storage.size a.buf}))
      (fun p m hm => f (Storage.get a.buf (p.1 + B + m) (p.2 m hm))
        (Storage.get a.buf (p.1 + m) (by have := p.2 m hm; lia)))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_set_of_lt hax] }

theorem length_shape_diffStep (f : α → α → α) (a : NDArray α) (ax : Nat)
    (hax : ax < a.shape.length) : (diffStep f a ax hax).shape.length = a.shape.length := by
  simp [diffStep]

/-- `n` steps of `diffStep` along the axis `ax`, as NumPy's `diff` with `n` applies
`f(a[1:], a[:-1])` `n` times. -/
@[specialize] def diffIter (f : α → α → α) :
    (n : Nat) → (a : NDArray α) → (ax : Nat) → ax < a.shape.length → NDArray α
  | 0, a, _, _ => a
  | n + 1, a, ax, hax =>
    diffIter f n (diffStep f a ax hax) ax (by rw [length_shape_diffStep]; exact hax)

theorem broadcastsTo_nil (r : Shape) : BroadcastsTo [] r :=
  ⟨Nat.zero_le _, by simp⟩

/-- An array `prepend` or `append` of `diff` along the axis `ax` of `a`: a 0-dimensional array is
broadcast to the shape of `a` with one entry along `ax`, as NumPy does. -/
def diffEdge (a : NDArray α) (ax : Nat) (b : NDArray α) : NDArray α :=
  if h : b.ndim = 0 then
    b.broadcastTo (a.shape.set ax 1) (by
      rw [List.length_eq_zero_iff.1 h]; exact broadcastsTo_nil _)
  else b

/-- The arrays that `diff` concatenates along its axis: `prepend`, `a`, `append`. -/
def diffParts (a : NDArray α) (ax : Nat) (prepend append : Option (NDArray α)) : List (NDArray α) :=
  (prepend.map (diffEdge a ax)).toList ++ a :: (append.map (diffEdge a ax)).toList

theorem lt_ndim_concat {as : List (NDArray α)} {ax : Nat} (h : ConcatCompat (shapes as) ax) :
    ax < (concat as ax h).shape.length := by
  rw [shape_concat, concatShape, List.length_set]
  exact h.axis_lt

/-- NumPy's `diff(a, n, axis, prepend, append)` for the operation `f` instead of the subtraction:
NumPy uses `f = (· - ·)` (`diff?`), and `!=` on booleans. With `n = 0` the result is `a`, as in
NumPy, whatever the other arguments. Otherwise `prepend` and `append` (0-dimensional ones are
broadcast to one entry along the axis) are concatenated with `a` along `axis` (possibly negative),
and `diffStep` is applied `n` times. Returns `none` where NumPy raises: for a 0-dimensional `a`, an
axis out of range, or arrays `prepend` and `append` that cannot be concatenated with `a`. -/
@[specialize] def diffWith? (f : α → α → α) (a : NDArray α) (n : Nat := 1) (axis : Int := -1)
    (prepend append : Option (NDArray α) := none) : Option (NDArray α) :=
  if n = 0 then some a
  else
    match h : normalizeAxis a.ndim axis with
    | none => none
    | some ax =>
      if prepend.isNone && append.isNone then some (diffIter f n a ax (normalizeAxis_lt h))
      else if hc : ConcatCompat (shapes (diffParts a ax prepend append)) ax then
        some (diffIter f n (concat _ ax hc) ax (lt_ndim_concat hc))
      else none

/-- NumPy's `diff(a, n, axis, prepend, append)`: the `n`-th differences `a[i + 1] - a[i]` along
`axis` (`diffWith?`). Returns `none` where NumPy raises. NumPy uses `!=` instead of `-` on
booleans: use `diffWith? (· != ·)`. -/
@[specialize] def diff? [Sub α] (a : NDArray α) (n : Nat := 1) (axis : Int := -1)
    (prepend append : Option (NDArray α) := none) : Option (NDArray α) :=
  diffWith? (· - ·) a n axis prepend append

/-- NumPy's `diff(a, n, axis, prepend, append)` (`diff?`). Panics where NumPy raises. -/
@[specialize] def diff! [Sub α] (a : NDArray α) (n : Nat := 1) (axis : Int := -1)
    (prepend append : Option (NDArray α) := none) : NDArray α :=
  getOrPanic (diff? a n axis prepend append) "diff: invalid axis or arrays"

/-! ### Broadcasting several arrays -/

/-- Broadcasts each array of `as` to the shape `r`, their common shape. An array that already has
the shape `r` is returned as it is. -/
def broadcastArrays (as : List (NDArray α)) (r : Shape)
    (h : broadcastShapesList (shapes as) = some r) : List (NDArray α) :=
  List.ofFn fun k : Fin as.length =>
    as[k].broadcastIfNeeded r
      (broadcastsTo_of_broadcastShapesList h _ (List.mem_map_of_mem (List.getElem_mem k.2)))

/-- NumPy's `broadcast_arrays(*as)`: the arrays `as` broadcast to their common shape, or `none` if
their shapes do not broadcast together. -/
def broadcastArrays? (as : List (NDArray α)) : Option (List (NDArray α)) :=
  match h : broadcastShapesList (shapes as) with
  | some r => some (broadcastArrays as r h)
  | none => none

/-- NumPy's `broadcast_arrays(*as)` (`broadcastArrays?`). Panics if the shapes do not broadcast
together. -/
def broadcastArrays! (as : List (NDArray α)) : List (NDArray α) :=
  getOrPanic (broadcastArrays? as) "broadcast_arrays: shapes do not broadcast together"

end NDArray

end Numeric
