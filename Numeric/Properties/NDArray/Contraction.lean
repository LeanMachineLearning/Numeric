/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Contraction
import all Numeric.NDArray.Contraction
public import Numeric.Properties.NDArray.Linalg
import all Numeric.NDArray.Linalg

/-!
# Properties of `Numeric.NDArray.Contraction`

The theorems about `tensordotAxes?`, `vecdotCore?` and their callers, proved from those of their
code `tensordotAxesImpl?` and `vecdotCoreImpl?` (`Numeric.Properties.NDArray.Contraction.Impl`)
through the `@[csimp]` theorems.

* `isSome_tensordotAxes?_iff`, `shape_tensordotAxes?`, `getElem_tensordotAxes?`: when `tensordot`
  with lists of axes succeeds, its shape and its entries; `tensordotAxes?_eq`: it is `tensordot?`
  of the arrays with the contracted axes moved.
* `isSome_tensordotAxes?_singleton_iff`, `shape_tensordotAxes?_singleton`,
  `getElem_tensordotAxes?_singleton`: the same over one axis of each factor, with the multi-indices
  of the factors written with `List.insertIdx`.
* `isSome_vecdotCore?_iff`, `shape_vecdotCore?`, `getElem_vecdotCore?` (`vecdotCore?_eq_ofFn`):
  `vecdotCore?` succeeds when the axis is in range for both arrays, the contracted axes have the
  same length, and the other axes broadcast together, to the shape of the result. The entry at `J` is the
  sum over `k` of the products of the entries of `a` and `b` at `J` broadcast to their other axes,
  with `k` inserted at the contracted axis.
* `isSome_vecdot?_iff`, `shape_vecdot?`, `getElem_vecdot?`: `vecdot?` is `vecdotCore?` on the
  conjugates of the entries of `a`, as the array API's `vecdot`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### `tensordot` with lists of axes -/

/-- `tensordotAxes?` with valid axes is `tensordot?` of the arrays whose contracted axes are moved
to the end of `a` and to the front of `b`. -/
theorem tensordotAxes?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) {axesA axesB : List Int}
    {ax bx : List Nat} (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx)
    (hlen : ax.length = bx.length) :
    a.tensordotAxes? b axesA axesB =
      (a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))).tensordot?
      (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length := by
  rw [tensordotAxes?_eq_tensordotAxesImpl?]
  exact tensordotAxesImpl?_eq a b hax hbx hlen

theorem tensordotAxes?_eq_none_of_length [Add α] [Mul α] [Zero α] (a b : NDArray α)
    {axesA axesB : List Int} {ax bx : List Nat} (hax : tdAxes? a.ndim axesA = some ax)
    (hbx : tdAxes? b.ndim axesB = some bx) (hlen : ax.length ≠ bx.length) :
    a.tensordotAxes? b axesA axesB = none := by
  rw [tensordotAxes?_eq_tensordotAxesImpl?]
  exact tensordotAxesImpl?_eq_none_of_length a b hax hbx hlen

/-- `tensordotAxes?` succeeds exactly when the axes are valid, as many in both lists, and the
lengths of the paired axes agree. -/
theorem isSome_tensordotAxes?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    (a.tensordotAxes? b axesA axesB).isSome ↔
      ∃ ax bx, tdAxes? a.ndim axesA = some ax ∧ tdAxes? b.ndim axesB = some bx ∧
        tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  rw [tensordotAxes?_eq_tensordotAxesImpl?]
  exact isSome_tensordotAxesImpl?_iff a b axesA axesB

/-- When `tensordotAxes?` succeeds, the lengths of the paired axes agree. -/
theorem tdAxesShape_eq_of_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) :
    tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  exact tdAxesShape_eq_of_tensordotAxesImpl? (tensordotAxes?_eq_tensordotAxesImpl? ▸ h) hax hbx

/-- The shape of `tensordotAxes?`: the free axes of `a`, then those of `b`, each in increasing
order. -/
theorem shape_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) :
    c.shape = tdFreeShape a.shape ax ++ tdFreeShape b.shape bx := by
  exact shape_tensordotAxesImpl? (tensordotAxes?_eq_tensordotAxesImpl? ▸ h) hax hbx

/-- The entry of `tensordotAxes?` at `i ++ j` (free coordinates of `a`, then of `b`) is the sum,
in the row-major order of the multi-indices `k` of the contracted axes (in the order of `axesA`), of
`a[…] * b[…]`, accumulated from `0`. The multi-index of `a` has the coordinates `i` at its free
axes and `k` at the axes `ax` (`permuteSource`), and that of `b` has `k` at the axes `bx` and `j`
at its free axes. -/
theorem getElem_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) {i j : List Nat}
    (hi : InBounds i (tdFreeShape a.shape ax)) (hj : InBounds j (tdFreeShape b.shape bx))
    (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (tdAxesShape a.shape ax).size (fun acc t =>
      acc + a[permuteSource (freeAxes a.ndim ax ++ ax) a.ndim
          (i ++ unflattenIndex (tdAxesShape a.shape ax) t)]'(inBounds_tdLeft hax hi t.isLt) *
        b[permuteSource (bx ++ freeAxes b.ndim bx) b.ndim
          (unflattenIndex (tdAxesShape a.shape ax) t ++ j)]'(inBounds_tdRight hbx
            (tdAxesShape_eq_of_tensordotAxes? h hax hbx) hj t.isLt)) 0 := by
  exact getElem_tensordotAxesImpl? (tensordotAxes?_eq_tensordotAxesImpl? ▸ h) hax hbx hi hj hij

/-- `tensordotAxes!` is `tensordotAxes?` when the axes fit. -/
theorem tensordotAxes!_eq_of_tensordotAxes? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxes? b axesA axesB = some c) :
    a.tensordotAxes! b axesA axesB = c := by
  unfold tensordotAxes!
  rw [h]

/-! ### Contracting one axis of each factor -/

/-- `tensordotAxes?` over one axis of each factor succeeds exactly when both axes are in range and
have the same length. -/
theorem isSome_tensordotAxes?_singleton_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (x y : Int) :
    (a.tensordotAxes? b [x] [y]).isSome ↔
      ∃ p q, normalizeAxis a.ndim x = some p ∧ normalizeAxis b.ndim y = some q ∧
        a.shape.getD p 0 = b.shape.getD q 0 := by
  rw [isSome_tensordotAxes?_iff]
  constructor
  · rintro ⟨ax, bx, hax, hbx, hs⟩
    cases hx : normalizeAxis a.ndim x with
    | none => rw [tdAxes?_singleton_eq_none hx] at hax; cases hax
    | some p =>
      cases hy : normalizeAxis b.ndim y with
      | none => rw [tdAxes?_singleton_eq_none hy] at hbx; cases hbx
      | some q =>
        rw [tdAxes?_singleton hx] at hax
        rw [tdAxes?_singleton hy] at hbx
        cases hax; cases hbx
        exact ⟨p, q, rfl, rfl, by simpa using hs⟩
  · rintro ⟨p, q, hp, hq, hs⟩
    exact ⟨[p], [q], tdAxes?_singleton hp, tdAxes?_singleton hq, by
      rw [tdAxesShape_singleton, tdAxesShape_singleton, hs]⟩

/-- The shape of `tensordotAxes?` over the axis `p` of `a` and the axis `q` of `b`: the other axes
of `a`, then the other axes of `b`. -/
theorem shape_tensordotAxes?_singleton [Add α] [Mul α] [Zero α] {a b c : NDArray α} {x y : Int}
    (h : a.tensordotAxes? b [x] [y] = some c) {p q : Nat} (hp : normalizeAxis a.ndim x = some p)
    (hq : normalizeAxis b.ndim y = some q) :
    c.shape = a.shape.eraseIdx p ++ b.shape.eraseIdx q := by
  rw [shape_tensordotAxes? h (tdAxes?_singleton hp) (tdAxes?_singleton hq),
    tdFreeShape_singleton (normalizeAxis_lt hp), tdFreeShape_singleton (normalizeAxis_lt hq)]

/-- When `tensordotAxes?` over one axis of each factor succeeds, the two axes have the same
length. -/
theorem getD_eq_of_tensordotAxes?_singleton [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {x y : Int} (h : a.tensordotAxes? b [x] [y] = some c) {p q : Nat}
    (hp : normalizeAxis a.ndim x = some p) (hq : normalizeAxis b.ndim y = some q) :
    a.shape.getD p 0 = b.shape.getD q 0 := by
  have := tdAxesShape_eq_of_tensordotAxes? h (tdAxes?_singleton hp) (tdAxes?_singleton hq)
  simpa using this

/-- The entries of `tensordotAxes?` over the axis `p` of `a` and the axis `q` of `b`, both of length
`n`: the entry at `i ++ j` is `a[i'₀] * b[j'₀] + ⋯ + a[i'ₙ₋₁] * b[j'ₙ₋₁]`, accumulated from `0` from
left to right, where `i'ₖ` is `i` with `k` inserted at `p` and `j'ₖ` is `j` with `k` inserted at
`q`. -/
theorem getElem_tensordotAxes?_singleton [Add α] [Mul α] [Zero α] {a b c : NDArray α} {x y : Int}
    (h : a.tensordotAxes? b [x] [y] = some c) {p q : Nat} (hp : normalizeAxis a.ndim x = some p)
    (hq : normalizeAxis b.ndim y = some q) {i j : List Nat} (hi : InBounds i (a.shape.eraseIdx p))
    (hj : InBounds j (b.shape.eraseIdx q)) (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (a.shape.getD p 0) (fun acc k =>
      acc + a[i.insertIdx p k]'(hi.insertIdx_getD (normalizeAxis_lt hp) k.isLt) *
        b[j.insertIdx q k]'(hj.insertIdx_getD (normalizeAxis_lt hq)
          (getD_eq_of_tensordotAxes?_singleton h hp hq ▸ k.isLt))) 0 := by
  have hpl := normalizeAxis_lt hp
  have hql := normalizeAxis_lt hq
  have hil : i.length = a.ndim - 1 := by
    rw [hi.length_eq, List.length_eraseIdx_of_lt hpl]; rfl
  have hjl : j.length = b.ndim - 1 := by
    rw [hj.length_eq, List.length_eraseIdx_of_lt hql]; rfl
  rw [getElem_tensordotAxes? h (tdAxes?_singleton hp) (tdAxes?_singleton hq)
    ((tdFreeShape_singleton hpl).symm ▸ hi) ((tdFreeShape_singleton hql).symm ▸ hj) hij]
  refine Eq.trans ?_ (Fin.foldl_cast (n := (tdAxesShape a.shape [p]).size)
    (by simp only [tdAxesShape_singleton, size_cons, size_nil, Nat.mul_one]) _ 0)
  congr 1
  funext acc k
  congr 2
  · apply getElem_congr
    simp only [tdAxesShape_singleton, unflattenIndex_singleton, freeAxes_singleton]
    exact permuteSource_erase_range_append hpl hil k
  · apply getElem_congr
    simp only [tdAxesShape_singleton, unflattenIndex_singleton, freeAxes_singleton,
      List.singleton_append]
    exact permuteSource_cons_erase_range hql hjl k

/-! ### `vecdot` -/

/-- `vecdotCore?` when the axes are in range, the contracted axes have the same length `n` and the
other axes broadcast to `r`: the array of shape `r` whose entry at `J` is
`a[J'₀] * b[J''₀] + ⋯ + a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right, where
`J'ₖ` is `J` broadcast to the other axes of `a`, with `k` inserted at the axis `ka`, and `J''ₖ`
the same for `b`. -/
theorem vecdotCore?_eq_ofFn [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int} {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    (hn : a.shape.getD ka 0 = b.shape.getD kb 0) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) :
    a.vecdotCore? b axis = some (ofFn r fun J hJ => Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(inBounds_vecdot_left
          (normalizeAxis_lt hka) hr hJ k.isLt) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr hJ (hn ▸ k.isLt))) 0) := by
  rw [vecdotCore?_eq_vecdotCoreImpl?]
  exact vecdotCoreImpl?_eq_ofFn a b hka hkb hn hr

/-- `vecdotCore?` fails when an axis is out of range. -/
theorem vecdotCore?_eq_none_of_axis [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int}
    (h : normalizeAxis a.ndim axis = none ∨ normalizeAxis b.ndim axis = none) :
    a.vecdotCore? b axis = none := by
  rw [vecdotCore?_eq_vecdotCoreImpl?]
  exact vecdotCoreImpl?_eq_none_of_axis a b h

/-- `vecdotCore?` fails when the contracted axes have different lengths, or when the other axes do not
broadcast together. -/
theorem vecdotCore?_eq_none [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int} {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    (h : a.shape.getD ka 0 ≠ b.shape.getD kb 0 ∨
      broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = none) :
    a.vecdotCore? b axis = none := by
  rw [vecdotCore?_eq_vecdotCoreImpl?]
  exact vecdotCoreImpl?_eq_none a b hka hkb h

/-- `vecdotCore?` succeeds exactly when the axis is in range for both arrays, the contracted axes have
the same length, and the other axes broadcast together. -/
theorem isSome_vecdotCore?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (axis : Int) :
    (a.vecdotCore? b axis).isSome ↔ ∃ ka kb, normalizeAxis a.ndim axis = some ka ∧
      normalizeAxis b.ndim axis = some kb ∧ a.shape.getD ka 0 = b.shape.getD kb 0 ∧
      (broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb)).isSome := by
  constructor
  · intro h
    cases hka : normalizeAxis a.ndim axis with
    | none => rw [vecdotCore?_eq_none_of_axis a b (Or.inl hka)] at h; cases h
    | some ka =>
      cases hkb : normalizeAxis b.ndim axis with
      | none => rw [vecdotCore?_eq_none_of_axis a b (Or.inr hkb)] at h; cases h
      | some kb =>
        refine ⟨ka, kb, rfl, rfl, ?_, ?_⟩
        · refine Classical.byContradiction fun hn => ?_
          rw [vecdotCore?_eq_none a b hka hkb (Or.inl hn)] at h; cases h
        · cases hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) with
          | none => rw [vecdotCore?_eq_none a b hka hkb (Or.inr hr)] at h; cases h
          | some r => rfl
  · rintro ⟨ka, kb, hka, hkb, hn, hr⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr
    rw [vecdotCore?_eq_ofFn a b hka hkb hn hr]
    rfl

/-- When `vecdotCore?` succeeds, the contracted axes have the same length. -/
theorem getD_eq_of_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {axis : Int}
    (h : a.vecdotCore? b axis = some c) {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) : a.shape.getD ka 0 = b.shape.getD kb 0 := by
  refine Classical.byContradiction fun hn => ?_
  rw [vecdotCore?_eq_none a b hka hkb (Or.inl hn)] at h
  cases h

/-- When `vecdotCore?` succeeds, the other axes broadcast together. -/
theorem isSome_broadcastShapes_of_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axis : Int} (h : a.vecdotCore? b axis = some c) {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb) :
    (broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb)).isSome := by
  cases hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) with
  | none => rw [vecdotCore?_eq_none a b hka hkb (Or.inr hr)] at h; cases h
  | some r => rfl

/-- The shape of `vecdotCore?`: the broadcast shape of the axes of `a` other than `ka` and the axes of
`b` other than `kb`. -/
theorem shape_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {axis : Int}
    (h : a.vecdotCore? b axis = some c) {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) : c.shape = r := by
  rw [vecdotCore?_eq_ofFn a b hka hkb (getD_eq_of_vecdotCore? h hka hkb) hr] at h
  rw [← Option.some.inj h]
  rfl

/-- The entries of `vecdotCore?`, the contracted axes having `n` entries: the entry at `J` is
`a[J'₀] * b[J''₀] + ⋯ + a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right, where `J'ₖ`
is `J` broadcast to the axes of `a` other than `ka`, with `k` inserted at the axis `ka`, and `J''ₖ`
the same for `b`. -/
theorem getElem_vecdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} {axis : Int}
    (h : a.vecdotCore? b axis = some c) {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) (J : List Nat)
    (hJ : InBounds J c.shape) :
    c[J] = Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(inBounds_vecdot_left
          (normalizeAxis_lt hka) hr (shape_vecdotCore? h hka hkb hr ▸ hJ) k.isLt) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr (shape_vecdotCore? h hka hkb hr ▸ hJ)
          (getD_eq_of_vecdotCore? h hka hkb ▸ k.isLt))) 0 := by
  have hn := getD_eq_of_vecdotCore? h hka hkb
  rw [vecdotCore?_eq_ofFn a b hka hkb hn hr] at h
  have e := Option.some.inj h
  subst e
  rw [getElem_ofFn]

/-! ### `vecdot?` -/

section Conjugate

variable [Conjugate α] [Add α] [Mul α] [Zero α]

/-- `vecdot?` is `vecdotCore?` on the conjugates of the entries of `a`. -/
theorem vecdot?_eq (a b : NDArray α) (axis : Int) :
    a.vecdot? b axis = a.conjugate.vecdotCore? b axis := by
  rfl

/-- On a real type, `vecdot?` is `vecdotCore?`: the conjugation does nothing. -/
theorem vecdot?_eq_vecdotCore? (a b : NDArray α) (axis : Int) (h : Conjugate.isReal α = true) :
    a.vecdot? b axis = a.vecdotCore? b axis := by
  rw [vecdot?_eq, conjugate_of_isReal a h]

/-- `vecdot?` succeeds exactly when the axis is in range for both arrays, the contracted axes have
the same length, and the other axes broadcast together. -/
theorem isSome_vecdot?_iff (a b : NDArray α) (axis : Int) :
    (a.vecdot? b axis).isSome ↔ ∃ ka kb, normalizeAxis a.ndim axis = some ka ∧
      normalizeAxis b.ndim axis = some kb ∧ a.shape.getD ka 0 = b.shape.getD kb 0 ∧
      (broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb)).isSome := by
  rw [vecdot?_eq, isSome_vecdotCore?_iff, ndim_conjugate, shape_conjugate]

/-- When `vecdot?` succeeds, the contracted axes have the same length. -/
theorem getD_eq_of_vecdot? {a b c : NDArray α} {axis : Int} (h : a.vecdot? b axis = some c)
    {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) : a.shape.getD ka 0 = b.shape.getD kb 0 := by
  rw [vecdot?_eq] at h
  simpa using getD_eq_of_vecdotCore? h (by simpa using hka) hkb

/-- The shape of `vecdot?`: the broadcast of the other axes of `a` and `b`. -/
theorem shape_vecdot? {a b c : NDArray α} {axis : Int} (h : a.vecdot? b axis = some c) {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    {r : Shape} (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) :
    c.shape = r := by
  rw [vecdot?_eq] at h
  exact shape_vecdotCore? h (by simpa using hka) hkb (by simpa using hr)

/-- The entries of `vecdot?`, the contracted axes having `n` entries: the entry at `J` is
`conj a[J'₀] * b[J''₀] + ⋯ + conj a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right,
where `J'ₖ` is `J` broadcast to the axes of `a` other than `ka`, with `k` inserted at the axis `ka`,
and `J''ₖ` likewise for `b`. As NumPy's `vecdot`, it conjugates the entries of `a`. -/
theorem getElem_vecdot? {a b c : NDArray α} {axis : Int} (h : a.vecdot? b axis = some c)
    {ka kb : Nat} (hka : normalizeAxis a.ndim axis = some ka)
    (hkb : normalizeAxis b.ndim axis = some kb) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) (J : List Nat)
    (hJ : InBounds J c.shape) :
    c[J] = Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + Conjugate.conj (a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(
          inBounds_vecdot_left (normalizeAxis_lt hka) hr (shape_vecdot? h hka hkb hr ▸ hJ)
            k.isLt)) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr (shape_vecdot? h hka hkb hr ▸ hJ)
          (getD_eq_of_vecdot? h hka hkb ▸ k.isLt))) 0 := by
  rw [vecdot?_eq] at h
  cases hc : Conjugate.isReal α
  · rw [conjugate_of_not_isReal a hc] at h
    rw [getElem_vecdotCore? h hka hkb hr J hJ]
    simp only [getElem_mapSame]
    rfl
  · rw [conjugate_of_isReal a hc] at h
    rw [getElem_vecdotCore? h hka hkb hr J hJ]
    simp only [Conjugate.conj_of_isReal hc]

end Conjugate

end NDArray

end Numeric
