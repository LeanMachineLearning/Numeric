/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Contraction.Impl
public import Numeric.Properties.NDArray.Linalg
import all Numeric.NDArray.Contraction.Impl

/-!
# Properties of `Numeric.NDArray.Contraction.Impl`

The theorems about the code of the contractions along lists of axes, from which the `@[csimp]`
theorems of `Numeric.NDArray.Contraction` follow: it computes the specifications `tensordotAxes?`
and `vecdotCore?`.

* `permuteDimsCopy?_eq`: `permuteDimsCopy?` is `permuteDims`.
* `tensordotAxesImpl?_eq`, `isSome_tensordotAxesImpl?_iff`, `shape_tensordotAxesImpl?`,
  `getElem_tensordotAxesImpl?`: when the code of `tensordot` with lists of axes succeeds, its shape
  and its entries, those of the specification `tensordotAxes?`.
* `moveaxisLast?_eq`, `isSome_moveaxisLast?_iff`, `shape_moveaxisLast?`, `getElem_moveaxisLast?`:
  moving an axis to the end; the entry at `i ++ [t]` is the entry at `i` with `t` inserted at the
  axis.
* `vecdotCoreImpl?_eq_ofFn`, `vecdotCoreImpl?_eq_none_of_axis`, `vecdotCoreImpl?_eq_none`: the code
  of `vecdot` computes the specification `vecdotCore?`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### `tensordot` with lists of axes -/

theorem permuteDimsCopy?_eq (a : NDArray α) {p : List Nat} (hp : IsPermutation p a.ndim) :
    a.permuteDimsCopy? p = some (a.permuteDims p hp) := by
  unfold permuteDimsCopy?
  split
  · rename_i h
    subst h
    rw [permuteDims_range]
  · simp [permuteDims?, hp]

/-- `tensordotAxesImpl?` with valid axes is `tensordot?` of the arrays whose contracted axes are moved
to the end of `a` and to the front of `b`. -/
theorem tensordotAxesImpl?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) {axesA axesB : List Int}
    {ax bx : List Nat} (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx)
    (hlen : ax.length = bx.length) :
    a.tensordotAxesImpl? b axesA axesB =
      (a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))).tensordot?
      (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length := by
  unfold tensordotAxesImpl?
  rw [hax, hbx]
  simp only [hlen, ↓reduceIte]
  rw [permuteDimsCopy?_eq a (isPermutation_freeAxes_append (nodup_of_tdAxes? hax)
    (lt_of_tdAxes? hax)), permuteDimsCopy?_eq b (isPermutation_append_freeAxes
    (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))]

theorem tensordotAxesImpl?_eq_none_of_length [Add α] [Mul α] [Zero α] (a b : NDArray α)
    {axesA axesB : List Int} {ax bx : List Nat} (hax : tdAxes? a.ndim axesA = some ax)
    (hbx : tdAxes? b.ndim axesB = some bx) (hlen : ax.length ≠ bx.length) :
    a.tensordotAxesImpl? b axesA axesB = none := by
  unfold tensordotAxesImpl?
  rw [hax, hbx]
  simp [hlen]

/-- `tensordotAxesImpl?` succeeds exactly when the axes are valid, as many in both lists, and the
lengths of the paired axes agree. -/
theorem isSome_tensordotAxesImpl?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    (a.tensordotAxesImpl? b axesA axesB).isSome ↔
      ∃ ax bx, tdAxes? a.ndim axesA = some ax ∧ tdAxes? b.ndim axesB = some bx ∧
        tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  constructor
  · intro h
    cases hax : tdAxes? a.ndim axesA with
    | none => simp [tensordotAxesImpl?, hax] at h
    | some ax =>
      cases hbx : tdAxes? b.ndim axesB with
      | none => simp [tensordotAxesImpl?, hax, hbx] at h
      | some bx =>
        refine ⟨ax, bx, rfl, rfl, ?_⟩
        by_cases hlen : ax.length = bx.length
        · rw [tensordotAxesImpl?_eq a b hax hbx hlen] at h
          unfold tensordot? at h
          split at h
          · rename_i hc
            exact (tdCheck_iff a b hax hbx hlen).1 hc
          · simp at h
        · rw [tensordotAxesImpl?_eq_none_of_length a b hax hbx hlen] at h
          simp at h
  · rintro ⟨ax, bx, hax, hbx, hs⟩
    have hlen : ax.length = bx.length := by
      have := congrArg List.length hs
      simpa using this
    rw [tensordotAxesImpl?_eq a b hax hbx hlen]
    unfold tensordot?
    simp only [(tdCheck_iff a b hax hbx hlen).2 hs, ↓reduceDIte, Option.isSome_some]

/-- When `tensordotAxesImpl?` succeeds, the lengths of the paired axes agree. -/
theorem tdAxesShape_eq_of_tensordotAxesImpl? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxesImpl? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) :
    tdAxesShape a.shape ax = tdAxesShape b.shape bx := by
  obtain ⟨ax', bx', hax', hbx', hs⟩ := (isSome_tensordotAxesImpl?_iff a b axesA axesB).1 (by simp [h])
  rw [hax] at hax'
  rw [hbx] at hbx'
  cases hax'
  cases hbx'
  exact hs

/-- The shape of `tensordotAxesImpl?`: the free axes of `a`, then those of `b`, each in increasing
order. -/
theorem shape_tensordotAxesImpl? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxesImpl? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) :
    c.shape = tdFreeShape a.shape ax ++ tdFreeShape b.shape bx := by
  have hs := tdAxesShape_eq_of_tensordotAxesImpl? h hax hbx
  have hlen : ax.length = bx.length := by simpa using congrArg List.length hs
  rw [tensordotAxesImpl?_eq a b hax hbx hlen] at h
  unfold tensordot? at h
  split at h
  · cases h
    simp only [tensordotCore, shape_reshape, tdFree1, tdFree2, ndim, shape_permuteDims,
      permuteShape_freeAxes_append, permuteShape_append_freeAxes, List.length_append,
      length_tdAxesShape]
    have hfa := length_tdFreeShape (s := a.shape) (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax)
    rw [show (tdFreeShape a.shape ax).length + ax.length - ax.length =
      (tdFreeShape a.shape ax).length by lia, List.take_left, hlen,
      List.drop_left' (by rw [length_tdAxesShape])]
  · cases h

/-- The entry of `tensordotAxesImpl?` at `i ++ j` (free coordinates of `a`, then of `b`) is the sum,
in the row-major order of the multi-indices `k` of the contracted axes (in the order of `axesA`), of
`a[…] * b[…]`, accumulated from `0`. The multi-index of `a` has the coordinates `i` at its free
axes and `k` at the axes `ax` (`permuteSource`), and that of `b` has `k` at the axes `bx` and `j`
at its free axes. -/
theorem getElem_tensordotAxesImpl? [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    {axesA axesB : List Int} (h : a.tensordotAxesImpl? b axesA axesB = some c) {ax bx : List Nat}
    (hax : tdAxes? a.ndim axesA = some ax) (hbx : tdAxes? b.ndim axesB = some bx) {i j : List Nat}
    (hi : InBounds i (tdFreeShape a.shape ax)) (hj : InBounds j (tdFreeShape b.shape bx))
    (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (tdAxesShape a.shape ax).size (fun acc t =>
      acc + a[permuteSource (freeAxes a.ndim ax ++ ax) a.ndim
          (i ++ unflattenIndex (tdAxesShape a.shape ax) t)]'(inBounds_tdLeft hax hi t.isLt) *
        b[permuteSource (bx ++ freeAxes b.ndim bx) b.ndim
          (unflattenIndex (tdAxesShape a.shape ax) t ++ j)]'(inBounds_tdRight hbx
            (tdAxesShape_eq_of_tensordotAxesImpl? h hax hbx) hj t.isLt)) 0 := by
  have hs := tdAxesShape_eq_of_tensordotAxesImpl? h hax hbx
  have hlen : ax.length = bx.length := by simpa using congrArg List.length hs
  rw [tensordotAxesImpl?_eq a b hax hbx hlen] at h
  unfold tensordot? at h
  split at h
  · rename_i hc
    cases h
    have hfa := length_tdFreeShape (s := a.shape) (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax)
    have e1 : tdFree1 (a.permuteDims (freeAxes a.ndim ax ++ ax) (isPermutation_freeAxes_append
        (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))) ax.length = tdFreeShape a.shape ax := by
      simp only [tdFree1, ndim, shape_permuteDims, permuteShape_freeAxes_append, List.length_append,
        length_tdAxesShape]
      rw [show (tdFreeShape a.shape ax).length + ax.length - ax.length =
        (tdFreeShape a.shape ax).length by lia, List.take_left]
    have e2 : tdFree2 (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length = tdFreeShape b.shape bx := by
      simp only [tdFree2, ndim, shape_permuteDims, permuteShape_append_freeAxes, hlen]
      exact List.drop_left' (by rw [length_tdAxesShape])
    have e3 : tdContracted (b.permuteDims (bx ++ freeAxes b.ndim bx) (isPermutation_append_freeAxes
        (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))) ax.length = tdAxesShape a.shape ax := by
      simp only [tdContracted, ndim, shape_permuteDims, permuteShape_append_freeAxes, hlen, hs]
      exact List.take_left' (by rw [length_tdAxesShape])
    rw [getElem_tensordotCore _ _ _ _ (e1 ▸ hi) (e2 ▸ hj)]
    simp only [getElem_permuteDims]
    exact foldl_unflattenIndex_congr e3 0 fun acc k hk =>
      acc + a[permuteSource (freeAxes a.ndim ax ++ ax) a.ndim (i ++ k)]'(inBounds_permuteSource
          (isPermutation_freeAxes_append (nodup_of_tdAxes? hax) (lt_of_tdAxes? hax))
          (by simp only [permuteShape_freeAxes_append]; exact inBounds_append hi hk)) *
        b[permuteSource (bx ++ freeAxes b.ndim bx) b.ndim (k ++ j)]'(inBounds_permuteSource
          (isPermutation_append_freeAxes (nodup_of_tdAxes? hbx) (lt_of_tdAxes? hbx))
          (by simp only [permuteShape_append_freeAxes, ← hs]; exact inBounds_append hk hj))
  · cases h

/-! ### Moving an axis to the end -/

/-- `moveaxisLast?` with an axis in range permutes the axes: the other axes in order, then `k`. -/
theorem moveaxisLast?_eq (a : NDArray α) {k : Nat} (hk : k < a.ndim) :
    a.moveaxisLast? k = some (a.permuteDims ((List.range a.ndim).erase k ++ [k])
      (isPermutation_erase_range_append hk)) := by
  unfold moveaxisLast?
  split
  · rename_i h
    have e : (List.range a.ndim).erase k ++ [k] = List.range a.ndim := by
      rw [show k = a.ndim - 1 by lia]; exact List.erase_range_sub_one_append_singleton (by lia)
    rw [permuteDims_congr a e, permuteDims_range]
  · simp only [moveaxis?, permuteDims?, moveaxisPerm_last hk, isPermutation_erase_range_append hk,
      hk, show a.ndim - 1 < a.ndim by lia, and_self, ↓reduceIte, ↓reduceDIte]

/-- `moveaxisLast?` succeeds exactly when the axis is in range. -/
theorem isSome_moveaxisLast?_iff (a : NDArray α) (k : Nat) :
    (a.moveaxisLast? k).isSome ↔ k < a.ndim := by
  constructor
  · intro h
    unfold moveaxisLast? at h
    split at h
    · lia
    · exact ((isSome_moveaxis? a k (a.ndim - 1)).1 h).1
  · intro hk
    simp [moveaxisLast?_eq a hk]

theorem lt_of_moveaxisLast? {a b : NDArray α} {k : Nat} (h : a.moveaxisLast? k = some b) :
    k < a.ndim :=
  (isSome_moveaxisLast?_iff a k).1 (by simp [h])

/-- The shape of `moveaxisLast?`: the other axes in order, then the axis `k`. -/
theorem shape_moveaxisLast? {a b : NDArray α} {k : Nat} (h : a.moveaxisLast? k = some b) :
    b.shape = a.shape.eraseIdx k ++ [a.shape.getD k 0] := by
  have hk := lt_of_moveaxisLast? h
  rw [moveaxisLast?_eq a hk] at h
  cases h
  simp only [shape_permuteDims, permuteShape, List.map_append, List.map_cons, List.map_nil]
  rw [show a.ndim = a.shape.length from rfl, map_erase_range hk]

/-- The entries of `moveaxisLast?`: the entry at `i ++ [t]` is the entry of `a` at `i` with `t`
inserted at the axis `k`. -/
theorem getElem_moveaxisLast? {a b : NDArray α} {k : Nat} (h : a.moveaxisLast? k = some b)
    {i : List Nat} {t : Nat} (hit : InBounds (i ++ [t]) b.shape) :
    b[i ++ [t]] = a[i.insertIdx k t]'(by
      have hit' := shape_moveaxisLast? h ▸ hit
      have hl : i.length = (a.shape.eraseIdx k).length := by
        have := hit'.length_eq; simp at this; lia
      exact (hit'.append_left hl).insertIdx_getD (lt_of_moveaxisLast? h)
        (hit'.append_right hl).1) := by
  have hk := lt_of_moveaxisLast? h
  have hit' := shape_moveaxisLast? h ▸ hit
  have hl : i.length = a.ndim - 1 := by
    have := hit'.length_eq
    simp [List.length_eraseIdx_of_lt (show k < a.shape.length from hk)] at this
    simp only [ndim]; lia
  rw [moveaxisLast?_eq a hk] at h
  cases h
  rw [getElem_permuteDims]
  exact getElem_congr (permuteSource_erase_range_append hk hl t) _

/-! ### `vecdot` -/

/-- `vecdotCoreImpl?` when the axes are in range, the contracted axes have the same length `n` and the
other axes broadcast to `r`: the array of shape `r` whose entry at `J` is
`a[J'₀] * b[J''₀] + ⋯ + a[J'ₙ₋₁] * b[J''ₙ₋₁]`, accumulated from `0` from left to right, where
`J'ₖ` is `J` broadcast to the other axes of `a`, with `k` inserted at the axis `ka`, and `J''ₖ`
the same for `b`. -/
theorem vecdotCoreImpl?_eq_ofFn [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int} {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    (hn : a.shape.getD ka 0 = b.shape.getD kb 0) {r : Shape}
    (hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = some r) :
    a.vecdotCoreImpl? b axis = some (ofFn r fun J hJ => Fin.foldl (a.shape.getD ka 0) (fun acc k =>
      acc + a[(broadcastIndex (a.shape.eraseIdx ka) J).insertIdx ka k]'(inBounds_vecdot_left
          (normalizeAxis_lt hka) hr hJ k.isLt) *
        b[(broadcastIndex (b.shape.eraseIdx kb) J).insertIdx kb k]'(inBounds_vecdot_right
          (normalizeAxis_lt hkb) hr hJ (hn ▸ k.isLt))) 0) := by
  have hka' := normalizeAxis_lt hka
  have hkb' := normalizeAxis_lt hkb
  obtain ⟨a', ha'⟩ : ∃ a', a.moveaxisLast? ka = some a' := ⟨_, moveaxisLast?_eq a hka'⟩
  obtain ⟨b', hb'⟩ : ∃ b', b.moveaxisLast? kb = some b' := ⟨_, moveaxisLast?_eq b hkb'⟩
  have sa := shape_moveaxisLast? ha'
  have sb := shape_moveaxisLast? hb'
  unfold vecdotCoreImpl?
  simp only [hka, hkb, ha', hb']
  split
  · -- A single vector `b`.
    rename_i hb1
    have hEb : b.shape.eraseIdx kb = [] := by
      have := congrArg List.length sb
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by simp only [ndim] at hb1; lia)
    rw [hEb, broadcastShapes_nil_right] at hr
    cases hr
    have e1 : a'.reshape? [(Shape.size a'.shape.dropLast : Int), (a'.shape.getLastD 0 : Int)] =
        some (a'.reshape [Shape.size (a.shape.eraseIdx ka), a.shape.getD ka 0] (by
          rw [sa, size_append]; simp)) := by
      rw [← reshape?_map_ofNat, sa, List.dropLast_concat, List.getLastD_concat]
      rfl
    have e2 : b'.reshape? [(b'.shape.getLastD 0 : Int), 1] =
        some (b'.reshape [a.shape.getD ka 0, 1] (by rw [sb, hEb, hn]; simp)) := by
      rw [← reshape?_map_ofNat, sb, List.getLastD_concat, hn]
      rfl
    rw [e1, e2]
    simp only
    rw [matmulND?_eq (A := []) (B := []) (batch := []) (p := Shape.size (a.shape.eraseIdx ka))
      (n := a.shape.getD ka 0) (q := 1) (by simp) (by simp) (broadcastShapes_self [])]
    simp only
    rw [show a'.shape.dropLast = a.shape.eraseIdx ka by rw [sa, List.dropLast_concat],
      reshape?_map_ofNat _ _ (by simp)]
    congr 1
    apply NDArray.ext (by simp)
    intro J h1 h2
    have hJ : InBounds J (a.shape.eraseIdx ka) := by simpa using h2
    rw [getElem_reshape, getElem_ofFn]
    have hidx : unflattenIndex (matmulCore (a'.reshape [Shape.size (a.shape.eraseIdx ka),
        a.shape.getD ka 0] (by rw [sa, size_append]; simp))
        (b'.reshape [a.shape.getD ka 0, 1] (by rw [sb, hEb, hn]; simp)) [] [] []
        (Shape.size (a.shape.eraseIdx ka)) (a.shape.getD ka 0) 1 (by simp) (by simp)
        (broadcastShapes_self [])).shape (flatIndex (a.shape.eraseIdx ka) J) =
        [] ++ [flatIndex (a.shape.eraseIdx ka) J, 0] := by
      rw [shape_matmulCore, List.nil_append, List.nil_append]
      have := unflattenIndex_pair (M := Shape.size (a.shape.eraseIdx ka))
        (I := flatIndex (a.shape.eraseIdx ka) J)
        (N := 1) (J := 0) (by decide)
      simpa using this
    rw [getElem_congr hidx, getElem_matmulCore]
    congr 1
    funext acc k
    congr 2
    · rw [getElem_reshape]
      have hl : (broadcastIndex (a.shape.eraseIdx ka) J) = J := broadcastIndex_self hJ
      have hk : flatIndex [Shape.size (a.shape.eraseIdx ka), a.shape.getD ka 0]
          (matmulLeftIndex [] [] ([] ++ [flatIndex (a.shape.eraseIdx ka) J, 0]) k) =
          flatIndex (a.shape.eraseIdx ka) J * a.shape.getD ka 0 + k := by
        simp [matmulLeftIndex, broadcastIndex, broadcastIndexAux]
      rw [getElem_congr (by rw [hk, sa, unflattenIndex_append_single hJ k.isLt]),
        getElem_moveaxisLast? ha']
      exact getElem_congr (by rw [hl]) _
    · rw [getElem_reshape]
      have hk : flatIndex [a.shape.getD ka 0, 1]
          (matmulRightIndex [] [] ([] ++ [flatIndex (a.shape.eraseIdx ka) J, 0]) k) = k := by
        simp [matmulRightIndex, broadcastIndex, broadcastIndexAux]
      have hk' : unflattenIndex b'.shape k = [] ++ [k.val] := by
        rw [sb, hEb, List.nil_append, ← hn, unflattenIndex_singleton]; rfl
      rw [getElem_congr (by rw [hk, hk']), getElem_moveaxisLast? hb']
      exact getElem_congr (by rw [hEb, broadcastIndex_nil]) _
  · -- Stacks of vectors.
    rename_i hb1
    have e1 : a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat) =
        some (a'.reshape (a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0]) (by
          rw [sa, size_append, size_append]; simp)) := by
      have e : a'.shape.insertIdx (a'.ndim - 1) 1 = a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0] := by
        rw [show a'.ndim - 1 = (a.shape.eraseIdx ka).length by simp [ndim, sa], sa,
          List.insertIdx_length_append_singleton]
      rw [e, reshape?_map_ofNat]
    have e2 : b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) =
        some (b'.reshape (b.shape.eraseIdx kb ++ [a.shape.getD ka 0, 1]) (by
          rw [sb, hn, size_append, size_append]; simp)) := by
      have e : b'.shape ++ [1] = b.shape.eraseIdx kb ++ [a.shape.getD ka 0, 1] := by
        rw [sb, hn]; simp
      rw [e, reshape?_map_ofNat]
    rw [e1, e2]
    simp only
    rw [matmulND?_eq (A := a.shape.eraseIdx ka) (B := b.shape.eraseIdx kb) (batch := r) (p := 1)
      (n := a.shape.getD ka 0) (q := 1) (by simp) (by simp) hr]
    simp only
    refine (reshape?_take_eq (r := r) (by rw [shape_matmulCore])).trans ?_
    congr 1
    apply NDArray.ext (by simp)
    intro J h1 h2
    have hJ : InBounds J r := by simpa using h2
    have hAB := broadcastsTo_of_broadcastShapes hr
    have hJa := inBounds_broadcastIndex hAB.1 hJ
    have hJb := inBounds_broadcastIndex hAB.2 hJ
    rw [getElem_reshape, getElem_ofFn]
    rw [getElem_congr (j := J ++ [0, 0])
      (by rw [shape_matmulCore]; exact unflattenIndex_append_one_one hJ), getElem_matmulCore]
    congr 1
    funext acc k
    have htake : (J ++ [0, 0]).take r.length = J := by
      rw [← hJ.length_eq, List.take_left]
    have hdrop : (J ++ [0, 0]).drop r.length = [0, 0] := by
      rw [← hJ.length_eq, List.drop_left]
    congr 2
    · rw [getElem_reshape]
      have hk : flatIndex (a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0])
          (matmulLeftIndex (a.shape.eraseIdx ka) r (J ++ [0, 0]) k) =
          flatIndex (a.shape.eraseIdx ka) (broadcastIndex (a.shape.eraseIdx ka) J) *
            a.shape.getD ka 0 + k := by
        simp only [matmulLeftIndex, htake, hdrop]
        rw [flatIndex_append_pair hJa.length_eq]
        simp
      rw [getElem_congr (by rw [hk, sa, unflattenIndex_append_single hJa k.isLt]),
        getElem_moveaxisLast? ha']
    · rw [getElem_reshape]
      have hk : flatIndex (b.shape.eraseIdx kb ++ [a.shape.getD ka 0, 1])
          (matmulRightIndex (b.shape.eraseIdx kb) r (J ++ [0, 0]) k) =
          flatIndex (b.shape.eraseIdx kb) (broadcastIndex (b.shape.eraseIdx kb) J) *
            a.shape.getD ka 0 + k := by
        simp only [matmulRightIndex, htake, hdrop]
        rw [flatIndex_append_pair hJb.length_eq]
        simp
      rw [getElem_congr (by rw [hk, sb, ← hn, unflattenIndex_append_single hJb k.isLt]),
        getElem_moveaxisLast? hb']

/-- `vecdotCoreImpl?` fails when an axis is out of range. -/
theorem vecdotCoreImpl?_eq_none_of_axis [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int}
    (h : normalizeAxis a.ndim axis = none ∨ normalizeAxis b.ndim axis = none) :
    a.vecdotCoreImpl? b axis = none := by
  unfold vecdotCoreImpl?
  rcases h with h | h <;> simp [h]

/-- `vecdotCoreImpl?` fails when the contracted axes have different lengths, or when the other axes do not
broadcast together. -/
theorem vecdotCoreImpl?_eq_none [Add α] [Mul α] [Zero α] (a b : NDArray α) {axis : Int} {ka kb : Nat}
    (hka : normalizeAxis a.ndim axis = some ka) (hkb : normalizeAxis b.ndim axis = some kb)
    (h : a.shape.getD ka 0 ≠ b.shape.getD kb 0 ∨
      broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = none) :
    a.vecdotCoreImpl? b axis = none := by
  have hka' := normalizeAxis_lt hka
  have hkb' := normalizeAxis_lt hkb
  obtain ⟨a', ha'⟩ : ∃ a', a.moveaxisLast? ka = some a' := ⟨_, moveaxisLast?_eq a hka'⟩
  obtain ⟨b', hb'⟩ : ∃ b', b.moveaxisLast? kb = some b' := ⟨_, moveaxisLast?_eq b hkb'⟩
  have sa := shape_moveaxisLast? ha'
  have sb := shape_moveaxisLast? hb'
  unfold vecdotCoreImpl?
  simp only [hka, hkb, ha', hb']
  split
  · rename_i hb1
    have hEb : b.shape.eraseIdx kb = [] := by
      have := congrArg List.length sb
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by simp only [ndim] at hb1; lia)
    have hn : a.shape.getD ka 0 ≠ b.shape.getD kb 0 := by
      rcases h with h | h
      · exact h
      · rw [hEb, broadcastShapes_nil_right] at h; cases h
    have e1 : a'.reshape? [(Shape.size a'.shape.dropLast : Int), (a'.shape.getLastD 0 : Int)] =
        some (a'.reshape [Shape.size (a.shape.eraseIdx ka), a.shape.getD ka 0] (by
          rw [sa, size_append]; simp)) := by
      rw [← reshape?_map_ofNat, sa, List.dropLast_concat, List.getLastD_concat]
      rfl
    have e2 : b'.reshape? [(b'.shape.getLastD 0 : Int), 1] =
        some (b'.reshape [b.shape.getD kb 0, 1] (by rw [sb, hEb]; simp)) := by
      rw [← reshape?_map_ofNat, sb, List.getLastD_concat]
      rfl
    rw [e1, e2]
    simp only
    rw [matmulND?_eq_none_of_ne (A := []) (B := []) (p := Shape.size (a.shape.eraseIdx ka))
      (n := a.shape.getD ka 0) (n' := b.shape.getD kb 0) (q := 1) (by simp) (by simp)
      (Ne.symm hn)]
  · rename_i hb1
    have e1 : a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat) =
        some (a'.reshape (a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0]) (by
          rw [sa, size_append, size_append]; simp)) := by
      have e : a'.shape.insertIdx (a'.ndim - 1) 1 =
          a.shape.eraseIdx ka ++ [1, a.shape.getD ka 0] := by
        rw [show a'.ndim - 1 = (a.shape.eraseIdx ka).length by simp [ndim, sa], sa,
          List.insertIdx_length_append_singleton]
      rw [e, reshape?_map_ofNat]
    have e2 : b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) =
        some (b'.reshape (b.shape.eraseIdx kb ++ [b.shape.getD kb 0, 1]) (by
          rw [sb, size_append, size_append]; simp)) := by
      have e : b'.shape ++ [1] = b.shape.eraseIdx kb ++ [b.shape.getD kb 0, 1] := by
        rw [sb]; simp
      rw [e, reshape?_map_ofNat]
    rw [e1, e2]
    simp only
    by_cases hn : a.shape.getD ka 0 = b.shape.getD kb 0
    · have hr : broadcastShapes (a.shape.eraseIdx ka) (b.shape.eraseIdx kb) = none := by
        rcases h with h | h
        · exact absurd hn h
        · exact h
      rw [matmulND?_eq_none_of_broadcast (A := a.shape.eraseIdx ka) (B := b.shape.eraseIdx kb)
        (p := 1) (n := a.shape.getD ka 0) (q := 1) (by simp) (by rw [shape_reshape, hn]) hr]
    · rw [matmulND?_eq_none_of_ne (A := a.shape.eraseIdx ka) (B := b.shape.eraseIdx kb) (p := 1)
        (n := a.shape.getD ka 0) (n' := b.shape.getD kb 0) (q := 1) (by simp) (by simp)
        (Ne.symm hn)]

end NDArray

end Numeric
