/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Contraction.Impl
public import Numeric.Properties.NDArray.Contraction.Impl
import all Numeric.NDArray.Contraction.Impl

/-!
# Contractions along lists of axes

`tensordotAxes?` (NumPy's `tensordot` with lists of axes) and `vecdotCore?` (the array API's
`vecdot`, without the conjugation) are specifications: when the axes fit, the `ofFn` whose entry is
the sum of the products of the entries of `a` and `b` over the contracted axes, accumulated from `0`
from left to right, as `Fin.foldl`. Their code, `tensordotAxesImpl?` and `vecdotCoreImpl?`
(`Numeric.NDArray.Contraction.Impl`), moves the contracted axes and runs a matrix product
(`matmulCore`); the `@[csimp]` theorems `tensordotAxes?_eq_tensordotAxesImpl?` and
`vecdotCore?_eq_vecdotCoreImpl?` substitute them in compiled code, from the theorems of
`Numeric.Properties.NDArray.Contraction.Impl` about the code. The properties of the specifications
are in `Numeric.Properties.NDArray.Contraction`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### `tensordot` with lists of axes -/

/-- NumPy's `tensordot(a, b, axes=(axesA, axesB))`: contracts the axes `axesA` of `a` with the axes
`axesB` of `b`, pairwise, which must have the same lengths. The axes may be negative, counted from
the end. The result has the free axes of `a`, then those of `b`, in their order. Its entry at
`i ++ j` is the sum of the products `a[…] * b[…]` over the multi-indices `k` of the contracted axes,
taken in the order of `axesA` (and `axesB`), in row-major order, accumulated from `0`
(`getElem_tensordotAxes?`): the multi-index of `a` has the coordinates `i` at its free axes and `k`
at the axes `axesA` (`permuteSource`), and that of `b` has `k` at the axes `axesB` and `j` at its
free axes. Returns `none`, where NumPy raises, if `axesA` and `axesB` have different lengths, if an
axis is out of range, if an axis appears twice in a list (also as a negative and a nonnegative
axis), or if the lengths of paired axes differ.

This is the specification; the code is `tensordotAxesImpl?`
(`tensordotAxes?_eq_tensordotAxesImpl?`), which moves the contracted axes of `a` to the end and those
of `b` to the front, as NumPy does, and multiplies the matrices of the reshaped arrays. -/
@[expose] noncomputable def tensordotAxes? [Add α] [Mul α] [Zero α] (a b : NDArray α)
    (axesA axesB : List Int) : Option (NDArray α) :=
  match hax : tdAxes? a.ndim axesA, hbx : tdAxes? b.ndim axesB with
  | some ax, some bx =>
    if hs : tdAxesShape a.shape ax = tdAxesShape b.shape bx then
      some (ofFn (tdFreeShape a.shape ax ++ tdFreeShape b.shape bx) fun J hJ =>
        Fin.foldl (tdAxesShape a.shape ax).size (fun acc t =>
          acc + a[permuteSource (freeAxes a.ndim ax ++ ax) a.ndim
              (J.take (tdFreeShape a.shape ax).length ++
                unflattenIndex (tdAxesShape a.shape ax) t)]'(
                inBounds_tdLeft hax hJ.take_append t.isLt) *
            b[permuteSource (bx ++ freeAxes b.ndim bx) b.ndim
              (unflattenIndex (tdAxesShape a.shape ax) t ++
                J.drop (tdFreeShape a.shape ax).length)]'(
                inBounds_tdRight hbx hs hJ.drop_append t.isLt)) 0)
    else none
  | _, _ => none

/-- The code of `tensordotAxes?` computes `tensordotAxes?`. -/
@[csimp] theorem tensordotAxes?_eq_tensordotAxesImpl? : @tensordotAxes? = @tensordotAxesImpl? := by
  funext α _ _ _ _ a b axesA axesB
  unfold tensordotAxes?
  split
  · rename_i ax bx hax hbx
    split
    · rename_i hs
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
        ((isSome_tensordotAxesImpl?_iff a b axesA axesB).2 ⟨ax, bx, hax, hbx, hs⟩)
      rw [hc, Option.some.injEq]
      apply NDArray.ext (by rw [shape_ofFn, shape_tensordotAxesImpl? hc hax hbx])
      intro J hJ hJc
      have hJ' : InBounds J (tdFreeShape a.shape ax ++ tdFreeShape b.shape bx) := hJ
      rw [getElem_ofFn,
        getElem_congr (List.take_append_drop (tdFreeShape a.shape ax).length J).symm hJc,
        getElem_tensordotAxesImpl? hc hax hbx hJ'.take_append hJ'.drop_append]
    · rename_i hs
      cases hc : a.tensordotAxesImpl? b axesA axesB with
      | none => rfl
      | some c => exact absurd (tdAxesShape_eq_of_tensordotAxesImpl? hc hax hbx) hs
  · rename_i hne
    unfold tensordotAxesImpl?
    split
    · rename_i ax bx hax hbx
      exact absurd hbx (hne ax bx hax)
    · rfl

/-- NumPy's `tensordot` with lists of axes, as `tensordotAxes?`. Panics if the axes do not fit. -/
@[expose] def tensordotAxes! [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    NDArray α :=
  match a.tensordotAxes? b axesA axesB with
  | some c => c
  | none =>
    panic! s!"tensordot: axes {axesA} and {axesB} do not fit the shapes {a.shape} and {b.shape}"

/-! ### `vecdot` -/

/-- `vecdot` without the conjugation: the sum of the products of the entries of `a` and `b` along
`axis` (the last one by default), whose lengths must agree, the other axes broadcasting together.
The entry at `J` is `a[J'₀] * b[J''₀] + ⋯ + a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to
right, where `J'ₖ` is `J` broadcast to the axes of `a` other than `ka`, with `k` inserted at the
axis `ka`, and `J''ₖ` the same for `b` (`getElem_vecdotCore?`).

This is the specification; the code is `vecdotCoreImpl?` (`vecdotCore?_eq_vecdotCoreImpl?`), which
runs as a batched matrix product of rows by columns. -/
@[expose] noncomputable def vecdotCore? [Add α] [Mul α] [Zero α] (a b : NDArray α)
    (axis : Int := -1) : Option (NDArray α) :=
  match hka : normalizeAxis a.ndim axis, hkb : normalizeAxis b.ndim axis with
  | some ka, some kb =>
    if hn : a.shape.getD ka 0 = b.shape.getD kb 0 then
      match hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) with
      | some r => some (ofFn r fun J hJ => Fin.foldl (a.shape.getD ka 0) (fun acc k =>
          acc + a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(inBounds_vecdot_left
              (normalizeAxis_lt hka) hr hJ k.isLt) *
            b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
              (normalizeAxis_lt hkb) hr hJ (hn ▸ k.isLt))) 0)
      | none => none
    else none
  | _, _ => none

/-- The code of `vecdotCore?` computes `vecdotCore?`. -/
@[csimp] theorem vecdotCore?_eq_vecdotCoreImpl? : @vecdotCore? = @vecdotCoreImpl? := by
  funext α _ _ _ _ a b axis
  unfold vecdotCore?
  split
  · rename_i ka kb hka hkb
    split
    · rename_i hn
      split
      · rename_i r hr
        rw [vecdotCoreImpl?_eq_ofFn a b hka hkb hn hr]
      · rename_i hr
        rw [vecdotCoreImpl?_eq_none a b hka hkb (Or.inr hr)]
    · rename_i hn
      rw [vecdotCoreImpl?_eq_none a b hka hkb (Or.inl hn)]
  · rename_i hne
    cases hka : normalizeAxis a.ndim axis with
    | none => rw [vecdotCoreImpl?_eq_none_of_axis a b (Or.inl hka)]
    | some ka =>
      cases hkb : normalizeAxis b.ndim axis with
      | none => rw [vecdotCoreImpl?_eq_none_of_axis a b (Or.inr hkb)]
      | some kb => exact absurd hkb (hne ka kb hka)

/-- The array API's `vecdot`, as NumPy's: the sum of the products of the conjugates of the entries
of `a` with the entries of `b` along `axis` (the last one by default), whose lengths must agree, the
other axes broadcasting together. On real entries the conjugation does nothing. -/
@[expose] def vecdot? [Add α] [Mul α] [Zero α] [Conjugate α] (a b : NDArray α) (axis : Int := -1) :
    Option (NDArray α) :=
  vecdotCore? a.conjugate b axis

end NDArray

end Numeric
