/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.AdvancedIndex.Defs
public import Numeric.NDArray.AdvancedIndex.Impl
public import Numeric.Properties.NDArray.AdvancedIndex.Impl
public import Numeric.ForLean.Fold
public import Numeric.NDArray.Search
public import Numeric.Properties.NDArray.Search
public import Numeric.NDArray.Index
public import Numeric.Properties.NDArray.Index
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex.Impl

/-!
# Advanced indexing

Indexing by arrays of integers and by boolean masks:

* `take a ind axis`, the array API's `take` (NumPy accepts index arrays of any shape): the positions
  `ind` along `axis`. Integer-array indexing along one axis, `a[:, …, :, ind]`, selects the same
  entries (`indexArray?`).
* `takeAlongAxis a ind axis`, the array API's `take_along_axis`: along `axis`, the positions `ind`,
  an array with as many axes as `a` that broadcasts with `a` along the other axes.
* `maskIndex a mask`, NumPy's `a[mask]` for a boolean array `mask` with the shape of the leading axes
  of `a`: the subarrays at the positions where `mask` is true, in row-major order.

Each is specified as a gather: the entry of the result at `j` is the entry of `a` at an explicit
multi-index (`takeSource` for `take`). Integer indices may be negative, and then count from the end
of the axis (`wrapIndex`). The specifications `take`, `takeAlongAxis` and `maskIndex` have their code
in `@[csimp]` twins, `takeImpl`, `takeAlongAxisImpl` and `maskIndexImpl`, which copy contiguous
blocks. The twins and their kernels are in `Numeric.NDArray.AdvancedIndex.Impl`, and the definitions
they share with the specifications (`wrapIndex`, `IndicesIn`, `takeShape`) in
`Numeric.NDArray.AdvancedIndex.Defs`.

## Assignment

NumPy's `a[mask] = v` and `a[:, …, :, ind] = v`, as functions returning the updated array: `setMask?`,
`fillMask?` (a scalar value), `setIndexArray?` and `fillIndexArray?`. The value `v` is broadcast to the
shape of the selection after NumPy's reshaping (`fancyShape?`); with repeated indices, the last write
wins, as in NumPy. On valid indices, `setMaskBy`, `fillMask`, `setIndexArray` and `fillIndexArray`
are specifications, scatters at `maskTarget` and `takeSource`; their code, in `@[csimp]` twins, writes
block by block, in place when the buffer of `a` is not shared (`scatterBlocks`; its writes are those
of the scatter, `scatter_eq_scatterBlocks` in `Numeric.Properties.NDArray.AdvancedIndex.Impl`).
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Indices -/

/-- Whether all the entries of `xs` lie in `[lo, hi)`. This is the specification; the code is
`allInImpl` (`allIn_eq_allInImpl`). -/
@[expose] noncomputable def allIn (xs : Array Int) (lo hi : Int) : Bool :=
  xs.toList.all fun x => decide (lo ≤ x) && decide (x < hi)

theorem allIn_iff (xs : Array Int) (lo hi : Int) :
    allIn xs lo hi = true ↔ ∀ x ∈ xs.toList, lo ≤ x ∧ x < hi := by
  rw [allIn, List.all_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- The code of `allIn` computes `allIn`. -/
@[csimp] theorem allIn_eq_allInImpl : @allIn = @allInImpl := by
  funext xs lo hi
  exact Bool.eq_iff_iff.2 ((allIn_iff xs lo hi).trans (allInImpl_iff xs lo hi).symm)

/-- Checked in one loop over the entries, without building a list. -/
instance (ind : NDArray Int) (n : Nat) : Decidable (IndicesIn ind n) :=
  decidable_of_iff (allIn ind.toArray (-(n : Int)) n = true) (by
    rw [allIn_iff]; rfl)

/-- An array of shape `s` with no entries. -/
@[expose] def NDArray.emptyWithShape {α : Type u} [Storage α] (s : Shape) (h : s.size = 0) :
    NDArray α :=
  NDArray.ofFn s fun _ hj => absurd (flatIndex_lt hj) (by rw [h]; exact Nat.not_lt_zero _)

/-! ### `take` -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- The multi-index of `a` read by `take a ind axis` at `j`, and written by the entry `j` of the
selection of `a[:, …, :, ind] = v`: `j` with its coordinates along the axes of `ind` replaced by the
entry of `ind` they designate, counted from the end of the axis (of length `n`) when negative. The
default `0` of the entry of `ind` is never read on the multi-indices of the selection
(`takeSource_eq`). -/
@[expose] def takeSource (n : Nat) (ind : NDArray Int) (axis : Nat) (j : List Nat) : List Nat :=
  j.take axis ++ wrapIndex n (ind[(j.drop axis).take ind.ndim]?.getD 0) :: j.drop (axis + ind.ndim)

theorem takeSource_eq {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hax : axis < a.ndim) (n : Nat)
    {j : List Nat} (hj : InBounds j (takeShape a.shape ind.shape axis)) :
    takeSource n ind axis j = j.take axis ++
      wrapIndex n (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax hj).2.1) ::
        j.drop (axis + ind.ndim) := by
  rw [takeSource, getElem?_pos ind ((j.drop axis).take ind.ndim) (takeShape_parts hax hj).2.1,
    Option.getD_some]

theorem inBounds_takeSource {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) {j : List Nat}
    (hj : InBounds j (takeShape a.shape ind.shape axis)) :
    InBounds (takeSource (a.shape.getD axis 0) ind axis j) a.shape := by
  rw [takeSource_eq hax _ hj]
  exact take_inBounds hax h hj _

/-- The positions `ind` along `axis`, as the array API's `take` (with index arrays of any shape, as
NumPy): the entry of the result at `j` is the entry of `a` at `takeSource`, `j` with the coordinates
of `ind` replaced by the entry of `ind` they designate. This is the specification; the code is
`takeImpl` (`take_eq_takeImpl`). -/
@[expose] noncomputable def take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  a.gather (takeShape a.shape ind.shape axis) (takeSource (a.shape.getD axis 0) ind axis)
    fun _ hj => inBounds_takeSource hax h hj

/-- The code of `take` computes `take`. -/
@[csimp] theorem take_eq_takeImpl : @take = @takeImpl := by
  funext α _ a ind axis hax h
  apply NDArray.ext (by rw [shape_takeImpl]; rfl)
  intro j hj _
  rw [getElem_takeImpl]
  simp only [take, getElem_gather]
  exact getElem_congr (takeSource_eq hax _ hj) _

/-- `take` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`; a 0-dimensional array accepts the axes `0` and `-1`, and is then flattened. Returns `none`
where NumPy raises: an axis out of range or an index out of range. As NumPy, the indices are not
checked when an axis before `axis` has length `0`, and the result is then empty. -/
@[expose] def take? (a : NDArray α) (ind : NDArray Int) (axis : Option Int) : Option (NDArray α) :=
  let bk : NDArray α × Option Nat := match axis with
    | none => (a.flatten, some 0)
    | some ax => if a.ndim = 0 then (a.flatten, normalizeAxis 1 ax) else (a, normalizeAxis a.ndim ax)
  match bk with
  | (_, none) => none
  | (b, some k) =>
    if hk : k < b.ndim then
      if h : IndicesIn ind (b.shape.getD k 0) then some (b.take ind k hk h)
      else if hz : Shape.size (b.shape.take k) = 0 then
        some (emptyWithShape (takeShape b.shape ind.shape k) (by
          simp only [takeShape, Shape.size_append, hz, Nat.zero_mul]))
      else none
    else none

/-- `take` as in NumPy. Panics where NumPy raises. -/
def take! (a : NDArray α) (ind : NDArray Int) (axis : Option Int := none) : NDArray α :=
  getOrPanic (a.take? ind axis) "take: invalid axis or index"

/-- Integer-array indexing along one axis, `a[:, …, :, ind]` with `axis` full slices first: the
entries of `take`, but NumPy checks every index. Returns `none` for an axis out of range or an index
out of range. -/
@[expose] def indexArray? (a : NDArray α) (ind : NDArray Int) (axis : Nat) : Option (NDArray α) :=
  if hk : axis < a.ndim then
    if h : IndicesIn ind (a.shape.getD axis 0) then some (a.take ind axis hk h) else none
  else none

/-! ### `take_along_axis` -/

/-- The positions `ind` along `axis`, as the array API's `take_along_axis`: `ind` has as many axes as
`a`, and the two broadcast together along the other axes, to `r` (with length `1` along `axis`). The
entry of the result at `j` is the entry of `a` at `j`, broadcast, with its coordinate along `axis`
replaced by the entry of `ind` at `j`, broadcast. This is the specification; the code is
`takeAlongAxisImpl` (`takeAlongAxis_eq_takeAlongAxisImpl`). -/
@[expose] noncomputable def takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
    a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
      (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
        (takeAlongAxis_axis_lt ha hi hax) hj)))]'(
      takeAlongAxis_inBounds ha hi hax h hj)

/-- The code of `takeAlongAxis` computes `takeAlongAxis`. -/
@[csimp] theorem takeAlongAxis_eq_takeAlongAxisImpl : @takeAlongAxis = @takeAlongAxisImpl := by
  funext α _ a ind axis r ha hi hax h
  apply NDArray.ext (by rw [shape_takeAlongAxisImpl]; rfl)
  intro j _ hj
  rw [getElem_takeAlongAxisImpl]
  simp only [takeAlongAxis, getElem_ofFn]

/-- `take_along_axis` as in NumPy: along `axis`, possibly negative, or of the flattened array if
`axis` is `none` (then `ind` must be 1-dimensional). Returns `none` where NumPy raises: arrays with
different numbers of axes, an axis out of range, shapes that do not broadcast, or an index out of
range. As NumPy, the indices are not checked when the result is empty. -/
@[expose] def takeAlongAxis? (a : NDArray α) (ind : NDArray Int) (axis : Option Int) :
    Option (NDArray α) :=
  let bk : Option (NDArray α × Nat) := match axis with
    | none => if ind.ndim = 1 then some (a.flatten, 0) else none
    | some ax => if a.ndim = ind.ndim then (normalizeAxis a.ndim ax).map fun k => (a, k) else none
  match bk with
  | none => none
  | some (b, k) =>
    if hk : k < b.ndim then
      match hr : broadcastCombine (b.shape.set k 1) (ind.shape.set k 1) with
      | none => none
      | some r =>
        if h : IndicesIn ind (b.shape.getD k 0) then
          some (b.takeAlongAxis ind k r (broadcastCombine_spec hr).1 (broadcastCombine_spec hr).2 hk h)
        else if hz : Shape.size (r.set k (ind.shape.getD k 0)) = 0 then some (emptyWithShape _ hz)
        else none
    else none

/-- `take_along_axis` as in NumPy. Panics where NumPy raises. -/
def takeAlongAxis! (a : NDArray α) (ind : NDArray Int) (axis : Option Int := some (-1)) : NDArray α :=
  getOrPanic (a.takeAlongAxis? ind axis) "take_along_axis: invalid axis, shapes or index"

/-! ### Boolean masks -/

/-- The row-major positions of the entries of `mask` that are `true`, in increasing order. This is
the specification; the code is `maskPositionsImpl` (`maskPositions_eq_maskPositionsImpl`). -/
@[expose] noncomputable def maskPositions (mask : NDArray Bool) : Array Nat :=
  ((mask.toList.zipIdx.filter (·.1)).map (·.2)).toArray

/-- The code of `maskPositions` computes `maskPositions`. -/
@[csimp] theorem maskPositions_eq_maskPositionsImpl : @maskPositions = @maskPositionsImpl := by
  funext mask
  apply Array.toList_inj.1
  rw [toList_maskPositionsImpl, maskPositions, List.toList_toArray]

theorem toList_maskPositions (mask : NDArray Bool) :
    (maskPositions mask).toList = ((mask.toList.zipIdx.filter (·.1)).map (·.2)) := by
  rw [maskPositions, List.toList_toArray]

theorem maskPositions_lt (mask : NDArray Bool) :
    ∀ i (hi : i < (maskPositions mask).size), (maskPositions mask)[i] < mask.shape.size := by
  intro i hi
  have hmem : (maskPositions mask)[i] ∈ (maskPositions mask).toList := by simp
  rw [toList_maskPositions] at hmem
  simp only [List.mem_map, List.mem_filter] at hmem
  obtain ⟨⟨x, k⟩, ⟨hk, -⟩, e⟩ := hmem
  have := (List.mem_zipIdx' hk).1
  simp only [length_toList] at this
  simp only at e
  lia

theorem nonzeroIndicesBy_eq_maskPositions (mask : NDArray Bool) :
    nonzeroIndicesBy id mask = (maskPositions mask).toList.map (unflattenIndex mask.shape) := by
  rw [toList_maskPositions, List.map_map]
  rfl

theorem size_maskPositions (mask : NDArray Bool) :
    (maskPositions mask).size = (nonzeroIndicesBy id mask).length := by
  rw [nonzeroIndicesBy_eq_maskPositions, List.length_map, Array.length_toList]

/-- Boolean-mask indexing `a[mask]`, for a mask with the shape of the leading axes of `a`: the
subarrays of `a` at the positions where `mask` is true, in row-major order, along a new first axis.
The entry at `k :: j` is the entry of `a` at the `k`-th multi-index of `nonzeroIndicesBy id mask`
followed by `j` (the defaults are never read on the multi-indices of the result:
`getElem_maskIndex`). This is the specification; the code is `maskIndexImpl`
(`maskIndex_eq_maskIndexImpl`). -/
@[expose] noncomputable def maskIndex (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) : NDArray α :=
  a.gather ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)
    (fun j => (nonzeroIndicesBy id mask).getD (j.headD 0) [] ++ j.tail) fun j hj => by
      match j, hj with
      | k :: rest, hj =>
        show InBounds ((nonzeroIndicesBy id mask).getD k [] ++ rest) a.shape
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1, Option.getD_some]
        exact maskIndex_inBounds h hj

/-- The code of `maskIndex` computes `maskIndex`. -/
@[csimp] theorem maskIndex_eq_maskIndexImpl : @maskIndex = @maskIndexImpl := by
  funext α _ a mask h
  apply NDArray.ext (by rw [shape_maskIndexImpl]; rfl)
  intro j hj _
  rw [getElem_maskIndexImpl]
  match j, hj with
  | k :: rest, hj =>
    simp only [maskIndex, getElem_gather]
    refine getElem_congr ?_ _
    have hk : k < (nonzeroIndicesBy id mask).length := hj.1
    show (nonzeroIndicesBy id mask).getD k [] ++ rest = (nonzeroIndicesBy id mask)[k] ++ rest
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Boolean-mask indexing `a[mask]` as in NumPy. Returns `none` where NumPy raises: a mask with more
axes than `a`, or whose shape is not the shape of the leading axes of `a`. NumPy also accepts an axis
of length `0` of the mask along an axis of any length of `a`; the mask has no entry, and the result
none either. -/
@[expose] def maskIndex? (a : NDArray α) (mask : NDArray Bool) : Option (NDArray α) :=
  if h : a.shape.take mask.ndim = mask.shape then some (a.maskIndex mask h)
  else if mask.ndim ≤ a.ndim ∧
      (List.zip (a.shape.take mask.ndim) mask.shape).all fun (n, m) => n == m || m == 0 then
    some (emptyWithShape (0 :: a.shape.drop mask.ndim) (by simp))
  else none

/-- Boolean-mask indexing `a[mask]` as in NumPy. Panics where NumPy raises. -/
def maskIndex! (a : NDArray α) (mask : NDArray Bool) : NDArray α :=
  getOrPanic (a.maskIndex? mask) "boolean index does not match the array"

end NDArray

/-! ### Assignment -/

/-- The shape that NumPy gives to a value of shape `s` assigned with advanced indexing to a selection
with `n` axes: a value with more axes is reshaped to its last `n` axes, which must then have as many
entries as the whole value. -/
@[expose] def fancyShape? (s : Shape) (n : Nat) : Option Shape :=
  if n < s.length then
    if Shape.size (s.drop (s.length - n)) = Shape.size s then some (s.drop (s.length - n)) else none
  else some s

theorem size_fancyShape? {s s' : Shape} {n : Nat} (h : fancyShape? s n = some s') :
    Shape.size s' = Shape.size s := by
  unfold fancyShape? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h; rfl

/-- Whether a boolean mask of shape `m` matches the leading axes `s` of an array as NumPy accepts it:
each axis of the mask has the length of the corresponding axis, or length `0`. -/
@[expose] def maskCompatible (s m : Shape) : Bool :=
  m.length ≤ s.length && (List.zip (s.take m.length) m).all fun (n, k) => n == k || k == 0

/-- The multi-index, in an array of shape `s`, of the entry `j` of the subarrays selected by a boolean
mask of shape `ms` (the leading axes of `s`) whose true entries are at the row-major positions `pos`:
the multi-index of the mask at the position `pos[j.headD 0]`, followed by `j.tail`. The defaults `0`
are never read on the multi-indices of the selection (`maskTarget_cons`). -/
@[expose] def maskTarget (ms : Shape) (pos : Array Nat) (j : List Nat) : List Nat :=
  unflattenIndex ms (pos.getD (j.headD 0) 0) ++ j.tail

theorem maskTarget_cons (ms : Shape) {pos : Array Nat} {k : Nat} (hk : k < pos.size) (r : List Nat) :
    maskTarget ms pos (k :: r) = unflattenIndex ms pos[k] ++ r := by
  simp only [maskTarget, List.headD_cons, List.tail_cons, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem hk, Option.getD_some]

theorem inBounds_maskTarget {s ms : Shape} {pos : Array Nat} (hs : s.take ms.length = ms)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < ms.size) {j : List Nat}
    (hj : InBounds j (pos.size :: s.drop ms.length)) : InBounds (maskTarget ms pos j) s := by
  match j, hj with
  | k :: r, hj =>
    have hk : k < pos.size := hj.1
    rw [maskTarget_cons ms hk, ← List.take_append_drop ms.length s, hs]
    exact inBounds_append (inBounds_unflattenIndex (hpos k hk)) hj.2

/-- The row-major position written by the entry `q * R + l` of the selection of a mask: entry `l` of
the block of the `q`-th true entry. -/
theorem flatIndex_maskTarget {s ms : Shape} {pos : Array Nat} (hs : s.take ms.length = ms)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < ms.size) {q l : Nat} (hq : q < pos.size)
    (hl : l < Shape.size (s.drop ms.length)) :
    flatIndex s (maskTarget ms pos (unflattenIndex (pos.size :: s.drop ms.length)
      (q * Shape.size (s.drop ms.length) + l))) = pos[q] * Shape.size (s.drop ms.length) + l := by
  simp only [unflattenIndex_cons, Nat.mul_add_div_of_lt hl, Nat.mul_add_mod_of_lt hl, maskTarget,
    List.headD_cons, List.tail_cons, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq,
    Option.getD_some]
  have e : ms ++ s.drop ms.length = s := by
    conv => rhs; rw [← List.take_append_drop ms.length s]
    rw [hs]
  conv => lhs; arg 1; rw [← e]
  rw [flatIndex_append (by simp), flatIndex_unflattenIndex (hpos q hq), flatIndex_unflattenIndex hl]

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entry of a 0-dimensional or one-entry array at any valid multi-index is its first entry. -/
theorem getElem_of_size_eq_one {v : NDArray α} (h1 : v.shape.size = 1) {i : List Nat}
    (hi : InBounds i v.shape) :
    v[i] = v.toArray[0]'(by rw [size_toArray, h1]; exact Nat.one_pos) := by
  rw [getElem_eq_toArray]
  have := flatIndex_lt hi
  exact _root_.getElem_congr_idx (by lia)

/-- The entry of `v` broadcast to `t` at the row-major position `k` of `t`, read in the buffer of
`broadcastIfNeeded`. -/
theorem getElem_broadcastIndex_unflattenIndex {v : NDArray α} {t : Shape} (hv : BroadcastsTo v.shape t)
    {k : Nat} (hk : k < t.size) (hj : InBounds (broadcastIndex v.shape (unflattenIndex t k)) v.shape) :
    v[broadcastIndex v.shape (unflattenIndex t k)] = Storage.get (v.broadcastIfNeeded t hv).buf k (by
      rw [(v.broadcastIfNeeded t hv).size_buf, shape_broadcastIfNeeded]; exact hk) := by
  rw [← getElem_broadcastIfNeeded v t hv _ (by simpa using inBounds_unflattenIndex hk),
    getElem_eq_toArray, Storage.get_eq']
  exact _root_.getElem_congr_idx (by rw [shape_broadcastIfNeeded, flatIndex_unflattenIndex hk])

/-- NumPy's `a[mask] = v` with the positions `pos` of the true entries of `mask` (`setMask`): the entry
`k :: r` of `v`, broadcast to `pos.size :: a.shape.drop mask.ndim`, is written at the multi-index of
the mask at `pos[k]`, followed by `r`, in row-major order (`maskTarget`). This is the specification;
the code is `setMaskByImpl` (`setMaskBy_eq_setMaskByImpl`). -/
@[expose] noncomputable def setMaskBy (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (pos : Array Nat)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size) (v : NDArray α)
    (hv : BroadcastsTo v.shape (pos.size :: a.shape.drop mask.ndim)) : NDArray α :=
  a.scatter (pos.size :: a.shape.drop mask.ndim) (maskTarget mask.shape pos)
    (fun _ hj => inBounds_maskTarget h hpos hj)
    fun j hj => v[broadcastIndex v.shape j]'(inBounds_broadcastIndex hv hj)

/-- The code of `setMaskBy` computes `setMaskBy`. -/
@[csimp] theorem setMaskBy_eq_setMaskByImpl : @setMaskBy = @setMaskByImpl := by
  funext α _ a mask h pos hpos v hv
  unfold setMaskByImpl scatterMask
  split
  · rename_i h1
    refine scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_cons ..)
      (fun q hq l hl => flatIndex_maskTarget h hpos hq hl) fun _ _ _ _ _ => ?_
    rw [getElem_of_size_eq_one h1, Storage.get_eq']
    rfl
  · refine scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_cons ..)
      (fun q hq l hl => flatIndex_maskTarget h hpos hq hl) fun q hq l hl hj => ?_
    exact getElem_broadcastIndex_unflattenIndex hv (by
      rw [size_cons]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl) _

/-- NumPy's `a[mask] = v`, for a mask with the shape of the leading axes of `a`: the subarrays of `a`
at the positions where `mask` is true are replaced, in row-major order, by those of `v` broadcast to
the shape of `a[mask]`. In place when the buffer of `a` is not shared. -/
@[expose, specialize] def setMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (v : NDArray α)
    (hv : BroadcastsTo v.shape ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) :
    NDArray α :=
  a.setMaskBy mask h (maskPositions mask) (maskPositions_lt mask) v (by rwa [size_maskPositions])

/-- NumPy's `a[mask] = x` for a scalar `x`, for a mask with the shape of the leading axes of `a`: the
entries of the subarrays of `a` at the positions where `mask` is true are replaced by `x`. This is
the specification; the code is `fillMaskImpl` (`fillMask_eq_fillMaskImpl`). -/
@[expose] noncomputable def fillMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) : NDArray α :=
  a.scatter ((maskPositions mask).size :: a.shape.drop mask.ndim)
    (maskTarget mask.shape (maskPositions mask))
    (fun _ hj => inBounds_maskTarget h (maskPositions_lt mask) hj) fun _ _ => x

/-- The code of `fillMask` computes `fillMask`. -/
@[csimp] theorem fillMask_eq_fillMaskImpl : @fillMask = @fillMaskImpl := by
  funext α _ a mask h x
  have e : maskPositions mask = maskPositionsImpl mask := congrFun maskPositions_eq_maskPositionsImpl mask
  unfold fillMaskImpl scatterMask
  exact scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (by rw [e]; exact size_cons ..)
    (fun q hq l hl => by rw [e]; exact flatIndex_maskTarget h (maskPositionsImpl_lt mask) hq hl)
    fun _ _ _ _ _ => rfl

/-- NumPy's `a[mask] = v`: `setMask` where NumPy accepts the mask and the value, and an error where
it raises. As in NumPy, a mask with the shape of `a` takes a 0- or 1-dimensional value, broadcast to
the number of true entries; another mask takes a value reshaped by `fancyShape?` and broadcast to the
shape of `a[mask]`. A mask with axes of length `0` where `a` has longer axes selects nothing. -/
@[expose] def setMask? (a : NDArray α) (mask : NDArray Bool) (v : NDArray α) :
    Except String (NDArray α) :=
  if h : a.shape.take mask.ndim = mask.shape then
    let pos := maskPositions mask
    let t := pos.size :: a.shape.drop mask.ndim
    if mask.ndim = a.ndim then
      if hv : v.ndim ≤ 1 ∧ BroadcastsTo v.shape t then
        .ok (a.setMaskBy mask h pos (maskPositions_lt mask) v hv.2)
      else .error s!"a boolean index of the shape of the array takes a 0- or 1-dimensional value of size 1 or {pos.size}, not of shape {v.shape}"
    else
      match hs : fancyShape? v.shape t.length with
      | some s =>
        if hv : BroadcastsTo s t then
          .ok (a.setMaskBy mask h pos (maskPositions_lt mask) (v.reshape s (size_fancyShape? hs)) hv)
        else .error s!"value array of shape {v.shape} could not be broadcast to indexing result of shape {t}"
      | none => .error s!"value array of shape {v.shape} could not be broadcast to indexing result of shape {t}"
  else if maskCompatible a.shape mask.shape then
    -- The mask has an axis of length `0`: nothing is selected.
    let t := 0 :: a.shape.drop mask.ndim
    match fancyShape? v.shape t.length with
    | some s =>
      if BroadcastsTo s t then .ok a
      else .error s!"value array of shape {v.shape} could not be broadcast to indexing result of shape {t}"
    | none => .error s!"value array of shape {v.shape} could not be broadcast to indexing result of shape {t}"
  else .error "boolean index did not match indexed array"

/-- NumPy's `a[mask] = v`. Panics where NumPy raises. -/
def setMask! (a : NDArray α) (mask : NDArray Bool) (v : NDArray α) : NDArray α :=
  match a.setMask? mask v with
  | .ok b => b
  | .error e => panic! e

/-- NumPy's `a[mask] = x` for a scalar `x`. Returns an error where NumPy raises: a mask that does not
match the leading axes of `a`. -/
@[expose] def fillMask? (a : NDArray α) (mask : NDArray Bool) (x : α) : Except String (NDArray α) :=
  if h : a.shape.take mask.ndim = mask.shape then .ok (a.fillMask mask h x)
  else if maskCompatible a.shape mask.shape then .ok a
  else .error "boolean index did not match indexed array"

/-- NumPy's `a[mask] = x` for a scalar `x`. Panics where NumPy raises. -/
def fillMask! (a : NDArray α) (mask : NDArray Bool) (x : α) : NDArray α :=
  match a.fillMask? mask x with
  | .ok b => b
  | .error e => panic! e

/-- NumPy's `a[:, …, :, ind] = v` with `axis` full slices first, for valid indices: the entries of `a`
selected as by `take a ind axis` are replaced by the entries of `v` broadcast to the shape of the
selection, in its row-major order (the entry `j` at `takeSource`): with repeated indices, the last
write wins. This is the specification; the code is `setIndexArrayImpl`
(`setIndexArray_eq_setIndexArrayImpl`). -/
@[expose] noncomputable def setIndexArray (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (v : NDArray α)
    (hv : BroadcastsTo v.shape (takeShape a.shape ind.shape axis)) : NDArray α :=
  a.scatter (takeShape a.shape ind.shape axis) (takeSource (a.shape.getD axis 0) ind axis)
    (fun _ hj => inBounds_takeSource hax h hj)
    fun j hj => v[broadcastIndex v.shape j]'(inBounds_broadcastIndex hv hj)

theorem size_takeShape {a : NDArray α} (ind : NDArray Int) (axis : Nat) :
    Shape.size (takeShape a.shape ind.shape axis) =
      Shape.size (a.shape.take axis) * ind.shape.size * Shape.size (a.shape.drop (axis + 1)) := by
  rw [takeShape, size_append, size_append, Nat.mul_assoc]

/-- The row-major position written by the entry `q * R + l` of the selection of `setIndexArray`: entry
`l` of the block of the position `q / M` of the axes before `axis` and of the entry `q % M` of `ind`. -/
theorem flatIndex_takeSource {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hax : axis < a.ndim)
    {q l : Nat} (hq : q < Shape.size (a.shape.take axis) * ind.shape.size)
    (hl : l < Shape.size (a.shape.drop (axis + 1))) :
    flatIndex a.shape (takeSource (a.shape.getD axis 0) ind axis (unflattenIndex
      (takeShape a.shape ind.shape axis) (q * Shape.size (a.shape.drop (axis + 1)) + l))) =
      (q / ind.shape.size * a.shape.getD axis 0 + wrapIndex (a.shape.getD axis 0)
        (ind.toArray[q % ind.shape.size]'(by
          rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq))) * Shape.size (a.shape.drop (axis + 1)) +
        l := by
  have hax' : axis < a.shape.length := hax
  have hp := Nat.div_lt_of_lt_mul' hq
  have hm := Nat.mod_lt_of_lt_mul hq
  have hlen : (a.shape.take axis).length = axis := by simp; lia
  -- The multi-index of the selection, in three parts.
  have hi : InBounds (unflattenIndex (a.shape.take axis) (q / ind.shape.size) ++
      (unflattenIndex ind.shape (q % ind.shape.size) ++ unflattenIndex (a.shape.drop (axis + 1)) l))
      (takeShape a.shape ind.shape axis) :=
    inBounds_append (inBounds_unflattenIndex hp)
      (inBounds_append (inBounds_unflattenIndex hm) (inBounds_unflattenIndex hl))
  have hk : q * Shape.size (a.shape.drop (axis + 1)) + l < Shape.size (takeShape a.shape ind.shape axis) := by
    rw [size_takeShape]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl
  have hu : unflattenIndex (takeShape a.shape ind.shape axis)
      (q * Shape.size (a.shape.drop (axis + 1)) + l) =
      unflattenIndex (a.shape.take axis) (q / ind.shape.size) ++
        (unflattenIndex ind.shape (q % ind.shape.size) ++ unflattenIndex (a.shape.drop (axis + 1)) l) := by
    apply flatIndex_injective (inBounds_unflattenIndex hk) hi
    rw [flatIndex_unflattenIndex hk, takeShape, flatIndex_append (by simp), flatIndex_append (by simp),
      flatIndex_unflattenIndex hp, flatIndex_unflattenIndex hm, flatIndex_unflattenIndex hl, size_append]
    conv => lhs; rw [← Nat.div_add_mod' q ind.shape.size]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hmi : InBounds (unflattenIndex ind.shape (q % ind.shape.size)) ind.shape :=
    inBounds_unflattenIndex hm
  have hw : ind[unflattenIndex ind.shape (q % ind.shape.size)]? =
      some (ind.toArray[q % ind.shape.size]'(by rw [size_toArray]; exact hm)) := by
    rw [getElem?_pos ind _ hmi, getElem_eq_toArray]
    exact congrArg some (_root_.getElem_congr_idx (flatIndex_unflattenIndex hm))
  have hl0 : (unflattenIndex (a.shape.take axis) (q / ind.shape.size)).length = axis := by
    rw [length_unflattenIndex, hlen]
  have hl1 : (unflattenIndex ind.shape (q % ind.shape.size)).length = ind.ndim := by
    simp [ndim]
  have hts : takeSource (a.shape.getD axis 0) ind axis (unflattenIndex (a.shape.take axis)
      (q / ind.shape.size) ++ (unflattenIndex ind.shape (q % ind.shape.size) ++
        unflattenIndex (a.shape.drop (axis + 1)) l)) =
      unflattenIndex (a.shape.take axis) (q / ind.shape.size) ++
        wrapIndex (a.shape.getD axis 0) (ind.toArray[q % ind.shape.size]'(by
          rw [size_toArray]; exact hm)) :: unflattenIndex (a.shape.drop (axis + 1)) l := by
    simp only [takeSource, List.take_left' hl0, List.drop_left' hl0, List.take_left' hl1, hw,
      Option.getD_some]
    rw [show axis + ind.ndim = (unflattenIndex (a.shape.take axis) (q / ind.shape.size) ++
        unflattenIndex ind.shape (q % ind.shape.size)).length by simp [hl0, hl1],
      ← List.append_assoc, List.drop_left]
  have e : a.shape.take axis ++ a.shape[axis] :: a.shape.drop (axis + 1) = a.shape :=
    List.take_append_getElem_cons_drop a.shape hax'
  rw [hu, hts]
  conv => lhs; arg 1; rw [← e]
  rw [flatIndex_append (by simp [hlen]), flatIndex_cons_cons, flatIndex_unflattenIndex hp,
    flatIndex_unflattenIndex hl, size_cons,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The code of `setIndexArray` computes `setIndexArray`. -/
@[csimp] theorem setIndexArray_eq_setIndexArrayImpl : @setIndexArray = @setIndexArrayImpl := by
  funext α _ a ind axis hax h v hv
  unfold setIndexArrayImpl scatterAxis
  split
  · rename_i h1
    refine scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_takeShape ind axis)
      (fun q hq l hl => flatIndex_takeSource hax hq hl) fun _ _ _ _ _ => ?_
    rw [getElem_of_size_eq_one h1, Storage.get_eq']
    rfl
  · refine scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_takeShape ind axis)
      (fun q hq l hl => flatIndex_takeSource hax hq hl) fun q hq l hl hj => ?_
    exact getElem_broadcastIndex_unflattenIndex hv (by
      rw [size_takeShape]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl) _

/-- NumPy's `a[:, …, :, ind] = x` for a scalar `x`, with `axis` full slices first, for valid indices:
the entries of `a` selected as by `take a ind axis` are replaced by `x`. This is the specification;
the code is `fillIndexArrayImpl` (`fillIndexArray_eq_fillIndexArrayImpl`). -/
@[expose] noncomputable def fillIndexArray (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (x : α) : NDArray α :=
  a.scatter (takeShape a.shape ind.shape axis) (takeSource (a.shape.getD axis 0) ind axis)
    (fun _ hj => inBounds_takeSource hax h hj) fun _ _ => x

/-- The code of `fillIndexArray` computes `fillIndexArray`. -/
@[csimp] theorem fillIndexArray_eq_fillIndexArrayImpl : @fillIndexArray = @fillIndexArrayImpl := by
  funext α _ a ind axis hax h x
  unfold fillIndexArrayImpl scatterAxis
  exact scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_takeShape ind axis)
    (fun q hq l hl => flatIndex_takeSource hax hq hl) fun _ _ _ _ _ => rfl

/-- NumPy's `a[:, …, :, ind] = v` with `axis` full slices first. A 0-dimensional `ind` is an integer,
as in NumPy (`setIndex?`). Otherwise the value is reshaped by `fancyShape?` and broadcast to the shape
of the selection, and every index must be valid. Returns an error where NumPy raises. -/
@[expose] def setIndexArray? (a : NDArray α) (ind : NDArray Int) (axis : Nat) (v : NDArray α) :
    Except String (NDArray α) :=
  if h0 : ind.shape = [] then
    a.setIndex? (List.replicate axis (.slice {}) ++ [.int (ind.item h0)]) v
  else if hax : axis < a.ndim then
    if h : IndicesIn ind (a.shape.getD axis 0) then
      let t := takeShape a.shape ind.shape axis
      match hs : fancyShape? v.shape t.length with
      | some s =>
        if hv : BroadcastsTo s t then
          .ok (a.setIndexArray ind axis hax h (v.reshape s (size_fancyShape? hs)) hv)
        else .error s!"value array of shape {v.shape} could not be broadcast to indexing result of shape {t}"
      | none => .error s!"value array of shape {v.shape} could not be broadcast to indexing result of shape {t}"
    else .error s!"index out of bounds for axis {axis} with size {a.shape.getD axis 0}"
  else .error "too many indices for array"

/-- NumPy's `a[:, …, :, ind] = v` with `axis` full slices first. Panics where NumPy raises. -/
def setIndexArray! (a : NDArray α) (ind : NDArray Int) (axis : Nat) (v : NDArray α) : NDArray α :=
  match a.setIndexArray? ind axis v with
  | .ok b => b
  | .error e => panic! e

/-- NumPy's `a[:, …, :, ind] = x` for a scalar `x`, with `axis` full slices first. A 0-dimensional
`ind` is an integer, as in NumPy (`fillIndex?`). Returns an error where NumPy raises. -/
@[expose] def fillIndexArray? (a : NDArray α) (ind : NDArray Int) (axis : Nat) (x : α) :
    Except String (NDArray α) :=
  if h0 : ind.shape = [] then
    a.fillIndex? (List.replicate axis (.slice {}) ++ [.int (ind.item h0)]) x
  else if hax : axis < a.ndim then
    if h : IndicesIn ind (a.shape.getD axis 0) then .ok (a.fillIndexArray ind axis hax h x)
    else .error s!"index out of bounds for axis {axis} with size {a.shape.getD axis 0}"
  else .error "too many indices for array"

/-- NumPy's `a[:, …, :, ind] = x` with `axis` full slices first. Panics where NumPy raises. -/
def fillIndexArray! (a : NDArray α) (ind : NDArray Int) (axis : Nat) (x : α) : NDArray α :=
  match a.fillIndexArray? ind axis x with
  | .ok b => b
  | .error e => panic! e

end NDArray

end Numeric
