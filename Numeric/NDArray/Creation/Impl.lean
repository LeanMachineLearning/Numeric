/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Creation.Defs
public import Numeric.NDArray.Broadcast
public import Numeric.Scalar.Float
public import Numeric.Scalar.Ops

/-!
# The code of the creation functions

The twins of the specifications of `Numeric.NDArray.Creation`, where `@[csimp]` theorems substitute
them in compiled code: buffer loops, with the quantities shared by all entries computed once, as
NumPy does.

* `arangeFillImpl` (`arangeFill`) computes `x1 - x0` once.
* `linspaceImpl` (`linspace`) computes the step once and decides once whether it is zero; its
  buffer loop is the kernel `linspaceBuild`.
* `geomspaceImpl?` (`geomspace?`) overwrites the first and last entries of `logspace`, computed from
  `linspaceImpl`.
* `spreadAlongImpl` (`spreadAlong`, the arrays of `meshgrid`) builds the result row by row.
* `trilImpl` and `triuImpl` (`tril`, `triu`) rewrite the buffer row by row, in place when it is not
  shared.

The theorems about this code are in `Numeric.Properties.NDArray.Creation.Impl`.
-/

public section

universe u

namespace Numeric

open Shape

/-- The number of entries of `t` is the product of the lengths of its axes up to `ax` and of the
lengths of the axes after `ax`. -/
theorem size_take_succ {t : Shape} {ax : Nat} (hax : ax < t.length) :
    size (t.take (ax + 1)) = size (t.take ax) * t[ax] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hax, Option.toList_some, size_append]
  simp

theorem size_take_mul_size_drop (t : Shape) (ax : Nat) :
    size (t.take ax) * size (t.drop ax) = size t := by
  rw [← size_append, List.take_append_drop]

theorem ne_nil_of_two_le_length {s : Shape} (h : 2 ≤ s.length) : s ≠ [] := by
  rintro rfl; simp at h

namespace NDArray

variable {α : Type u} [Storage α]

/-- `arangeFill` as a buffer loop, which computes `x1 - x0` once, as NumPy does. -/
@[specialize] def arangeFillImpl {α : Type u} [Storage α] [Add α] [Sub α] [Mul α] (idx : Nat → α)
    (n : Nat) (x0 x1 : α) : NDArray α where
  shape := [n]
  buf :=
    let d := x1 - x0
    Storage.ofFn n fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else x0 + idx i.1 * d
  size_buf := by simp

/-- The 1-dimensional array of length `num` whose entry `i` is `f i + start`, except the entry at
`last`, which is `stop`: the kernel of `linspaceImpl`. -/
@[specialize] def linspaceBuild {α : Type} [Storage α] [Add α] (start stop : α) (num last : Nat)
    (f : Nat → α) : NDArray α where
  shape := [num]
  buf := Storage.ofFn num fun i => if i.1 = last then stop else f i.1 + start
  size_buf := by simp

/-- `linspace` with the step computed once, and the case of a zero step decided once, as NumPy
does. -/
@[specialize] def linspaceImpl {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    [Div α] [BEq α] [Zero α] (start stop : α) (num : Nat) (endpoint : Bool := true) : NDArray α :=
  let div := if endpoint then num - 1 else num
  let delta := stop - start
  let last := if endpoint && 1 < num then num - 1 else num
  if 0 < div then
    let divα : α := castIdx div
    let step := delta / divα
    if step == 0 then linspaceBuild start stop num last fun i => castIdx i / divα * delta
    else linspaceBuild start stop num last fun i => castIdx i * step
  else linspaceBuild start stop num last fun i => castIdx i * delta

/-- `geomspace?` computed as NumPy does: the entries of `logspace` (here `linspaceImpl` mapped by
`Float.pow 10`), whose first and last entries are then overwritten, multiplied by the sign of
`start`. -/
def geomspaceImpl? (start stop : Float) (num : Nat) (endpoint : Bool := true) :
    Option (NDArray Float) :=
  if start == 0 || stop == 0 then none
  else
    let s := Scalar.sign start
    let a := start / s
    let b := stop / s
    let r := ((linspaceImpl (Float.log10 a) (Float.log10 b) num endpoint).map (Float.pow 10)).toArray
    let r := if 0 < num then r.set! 0 a else r
    let r := if 1 < num && endpoint then r.set! (num - 1) b else r
    some (ofArray [r.size] (r.map (· * s)) (by simp))

theorem pos_of_lt_size_take_succ {t : Shape} {ax : Nat} (hax : ax < t.length) {q : Nat}
    (hq : q < Shape.size (t.take (ax + 1))) : 0 < t[ax] := by
  rw [size_take_succ hax] at hq
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0, Nat.mul_zero] at hq
  exact Nat.not_lt_zero _ hq

/-- `spreadAlong`, built row by row. When `ax` is the last axis with more than one entry, each row of
the axes up to `ax` is a copy of `x`; otherwise the rows of the axes after `ax` are constant. -/
@[specialize] def spreadAlongImpl (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) : NDArray α :=
  let N := t[ax]
  let B := Shape.size (t.drop (ax + 1))
  if hB : B = 1 then
    { shape := t
      buf := Storage.ofFn2 (Shape.size (t.take ax)) N (fun _ _ => ())
        (fun _ l hl => Storage.get x.buf l (by rw [x.size_buf, ← hN]; exact hl))
      size_buf := by
        rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, ← Nat.mul_one (_ * N), ← hB,
          ← size_take_succ hax, size_take_mul_size_drop] }
  else
    { shape := t
      buf := Storage.ofFn2 (Shape.size (t.take (ax + 1))) B
        (fun q hq => Storage.get x.buf (q % N) (by
          rw [x.size_buf, ← hN]
          exact Nat.mod_lt _ (pos_of_lt_size_take_succ hax hq)))
        (fun v _ _ => v)
      size_buf := by
        rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_take_mul_size_drop] }

/-- `tril` as a rewrite of the buffer of `a`, row by row, in place when it is not shared. -/
@[specialize] def trilImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) : NDArray α :=
  have hr : a.shape ≠ [] := ne_nil_of_two_le_length h
  let N := a.shape.getD (a.ndim - 2) 0
  { shape := a.shape
    buf := Storage.mapRowsSame (Shape.size a.shape.dropLast) (a.shape.getLast hr)
      (fun q _ => (((q % N : Nat) : Int) + k + 1).toNat)
      (fun th l _ x => if l < th then x else 0)
      a.buf (by rw [a.size_buf, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf] }

/-- `triu` as a rewrite of the buffer of `a`, row by row, in place when it is not shared. -/
@[specialize] def triuImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) : NDArray α :=
  have hr : a.shape ≠ [] := ne_nil_of_two_le_length h
  let N := a.shape.getD (a.ndim - 2) 0
  { shape := a.shape
    buf := Storage.mapRowsSame (Shape.size a.shape.dropLast) (a.shape.getLast hr)
      (fun q _ => (((q % N : Nat) : Int) + k).toNat)
      (fun th l _ x => if th ≤ l then x else 0)
      a.buf (by rw [a.size_buf, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf] }

end NDArray

end Numeric
