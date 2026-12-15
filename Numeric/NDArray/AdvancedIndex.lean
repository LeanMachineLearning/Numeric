/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search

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
multi-index. Integer indices may be negative, and then count from the end of the axis (`wrapIndex`).
-/

@[expose] public section

universe u

namespace Numeric

open Shape

/-! ### Indices -/

/-- An index along an axis of length `n`, possibly negative and then counted from the end. -/
def wrapIndex (n : Nat) (x : Int) : Nat := (if x < 0 then x + n else x).toNat

theorem wrapIndex_lt {n : Nat} {x : Int} (h1 : -(n : Int) ≤ x) (h2 : x < n) : wrapIndex n x < n := by
  unfold wrapIndex
  split <;> lia

/-- The entries of `ind` are valid indices along an axis of length `n`: `-n ≤ x < n`. -/
def IndicesIn (ind : NDArray Int) (n : Nat) : Prop := ∀ x ∈ ind.toList, -(n : Int) ≤ x ∧ x < n

instance (ind : NDArray Int) (n : Nat) : Decidable (IndicesIn ind n) :=
  inferInstanceAs (Decidable (∀ x ∈ ind.toList, _))

theorem IndicesIn.wrapIndex_lt {ind : NDArray Int} {n : Nat} (h : IndicesIn ind n) {i : List Nat}
    (hi : InBounds i ind.shape) : wrapIndex n ind[i] < n := by
  have hmem : ind[i] ∈ ind.toList := by
    rw [NDArray.getElem_eq_toArray]
    simp [NDArray.toList]
  exact Numeric.wrapIndex_lt (h _ hmem).1 (h _ hmem).2

theorem InBounds.take_of_append {j : List Nat} {s t : Shape} (h : InBounds j (s ++ t)) :
    InBounds (j.take s.length) s := by
  have hl : s.length ≤ j.length := by rw [h.length_eq]; simp
  rw [← List.take_append_drop s.length j] at h
  exact h.append_left (by simp; lia)

theorem InBounds.drop_of_append {j : List Nat} {s t : Shape} (h : InBounds j (s ++ t)) :
    InBounds (j.drop s.length) t := by
  have hl : s.length ≤ j.length := by rw [h.length_eq]; simp
  rw [← List.take_append_drop s.length j] at h
  exact h.append_right (by simp; lia)

theorem take_append_getElem_cons_drop {β : Type u} (s : List β) {k : Nat} (hk : k < s.length) :
    s.take k ++ s[k] :: s.drop (k + 1) = s := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- An array of shape `s` with no entries. -/
def NDArray.emptyWithShape {α : Type u} [Storage α] (s : Shape) (h : s.size = 0) : NDArray α :=
  NDArray.ofFn s fun _ hj => absurd (flatIndex_lt hj) (by rw [h]; exact Nat.not_lt_zero _)

/-! ### `take` -/

/-- The shape of `take`: the axes of `s` before `axis`, the axes of the indices `t`, then the axes of
`s` after `axis`. -/
def takeShape (s t : Shape) (axis : Nat) : Shape := s.take axis ++ (t ++ s.drop (axis + 1))

theorem takeShape_parts {s t : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j (takeShape s t axis)) :
    InBounds (j.take axis) (s.take axis) ∧ InBounds ((j.drop axis).take t.length) t ∧
      InBounds (j.drop (axis + t.length)) (s.drop (axis + 1)) := by
  have hlen : (s.take axis).length = axis := by simp; lia
  have h1 := hj.take_of_append
  have h2 := hj.drop_of_append
  rw [hlen] at h1 h2
  refine ⟨h1, h2.take_of_append, ?_⟩
  have := h2.drop_of_append
  rwa [List.drop_drop] at this

namespace NDArray

variable {α : Type u} [Storage α]

theorem take_inBounds {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) {j : List Nat} (hj : InBounds j (takeShape a.shape ind.shape axis))
    (hm : InBounds ((j.drop axis).take ind.ndim) ind.shape) :
    InBounds (j.take axis ++ wrapIndex (a.shape.getD axis 0) ind[(j.drop axis).take ind.ndim] ::
      j.drop (axis + ind.ndim)) a.shape := by
  have hax' : axis < a.shape.length := hax
  obtain ⟨h1, -, h3⟩ := takeShape_parts hax' hj
  have hw := h.wrapIndex_lt hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some] at hw ⊢
  conv => rhs; rw [← take_append_getElem_cons_drop a.shape hax']
  exact inBounds_append h1 ⟨hw, h3⟩

/-- The positions `ind` along `axis`, as the array API's `take` (with index arrays of any shape, as
NumPy): the entry of the result at `j` is the entry of `a` at `j` with the coordinates of `ind`
replaced by the entry of `ind` they designate. -/
def take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  ofFn (takeShape a.shape ind.shape axis) fun j hj =>
    have hm := (takeShape_parts hax hj).2.1
    a[j.take axis ++ wrapIndex (a.shape.getD axis 0) ind[(j.drop axis).take ind.ndim] ::
      j.drop (axis + ind.ndim)]'(take_inBounds hax h hj hm)

@[simp] theorem shape_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.take ind axis hax h).shape = takeShape a.shape ind.shape axis := rfl

theorem getElem_take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat) (hj : InBounds j (a.take ind axis hax h).shape) :
    (a.take ind axis hax h)[j] =
      a[j.take axis ++ wrapIndex (a.shape.getD axis 0)
          (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax hj).2.1) ::
        j.drop (axis + ind.ndim)]'(take_inBounds hax h hj (takeShape_parts hax hj).2.1) := by
  simp [take]

/-- `take` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`; a 0-dimensional array accepts the axes `0` and `-1`, and is then flattened. Returns `none`
where NumPy raises: an axis out of range or an index out of range. As NumPy, the indices are not
checked when an axis before `axis` has length `0`, and the result is then empty. -/
def take? (a : NDArray α) (ind : NDArray Int) (axis : Option Int) : Option (NDArray α) :=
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

/-- `take?` succeeds along a valid axis of an array with axes, with valid indices. -/
theorem take?_eq {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (h : IndicesIn ind (a.shape.getD k 0)) :
    a.take? ind (some ax) = some (a.take ind k (normalizeAxis_lt hk) h) := by
  simp only [take?, hnd, ↓reduceIte, hk, normalizeAxis_lt hk, ↓reduceDIte, h]

/-- `take` as in NumPy. Panics where NumPy raises. -/
def take! (a : NDArray α) (ind : NDArray Int) (axis : Option Int := none) : NDArray α :=
  getOrPanic (a.take? ind axis) "take: invalid axis or index"

/-- Integer-array indexing along one axis, `a[:, …, :, ind]` with `axis` full slices first: the
entries of `take`, but NumPy checks every index. Returns `none` for an axis out of range or an index
out of range. -/
def indexArray? (a : NDArray α) (ind : NDArray Int) (axis : Nat) : Option (NDArray α) :=
  if hk : axis < a.ndim then
    if h : IndicesIn ind (a.shape.getD axis 0) then some (a.take ind axis hk h) else none
  else none

theorem indexArray?_eq {a : NDArray α} {ind : NDArray Int} {axis : Nat} (hk : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : a.indexArray? ind axis = some (a.take ind axis hk h) := by
  simp only [indexArray?, hk, h, ↓reduceDIte]

/-! ### `take_along_axis` -/

end NDArray

theorem BroadcastCompat.set : {s t : Shape} → BroadcastCompat s t → (k x : Nat) →
    BroadcastCompat (s.set k x) (t.set k x)
  | [], [], _, _, _ => trivial
  | _ :: _, _ :: _, h, 0, _ => ⟨Or.inl rfl, h.2⟩
  | _ :: _, _ :: _, h, k + 1, x => ⟨h.1, BroadcastCompat.set h.2 k x⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

namespace NDArray

variable {α : Type u} [Storage α]

theorem takeAlongAxis_inBounds_ind {ind : NDArray Int} {axis : Nat} {r : Shape}
    (hi : BroadcastCompat (ind.shape.set axis 1) r) (hax : axis < ind.ndim) {j : List Nat}
    (hj : InBounds j (r.set axis (ind.shape.getD axis 0))) :
    InBounds (broadcastIndexAux ind.shape j) ind.shape := by
  have hax' : axis < ind.shape.length := hax
  have := hi.set axis (ind.shape.getD axis 0)
  rw [List.set_set, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some,
    List.set_getElem_self] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some] at hj
  exact inBounds_broadcastIndexAux this hj

theorem takeAlongAxis_axis_lt {a : NDArray α} {ind : NDArray Int} {axis : Nat} {r : Shape}
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) : axis < ind.ndim := by
  have h1 := ha.length_eq
  have h2 := hi.length_eq
  simp only [List.length_set] at h1 h2
  simp only [ndim] at hax ⊢
  lia

theorem takeAlongAxis_inBounds {a : NDArray α} {ind : NDArray Int} {axis : Nat} {r : Shape}
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) {j : List Nat}
    (hj : InBounds j (r.set axis (ind.shape.getD axis 0))) :
    InBounds ((broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
      (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
        (takeAlongAxis_axis_lt ha hi hax) hj)))) a.shape := by
  have hax' : axis < a.shape.length := hax
  have hj0 : InBounds (j.set axis 0) (r.set axis 1) := hj.set_set (by decide)
  have hc := ha.set axis 1
  rw [List.set_set] at hc
  have hb := inBounds_broadcastIndexAux hc hj0
  have hw := h.wrapIndex_lt (takeAlongAxis_inBounds_ind hi
    (takeAlongAxis_axis_lt ha hi hax) hj)
  have e : a.shape.set axis (a.shape.getD axis 0) = a.shape := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some,
      List.set_getElem_self]
  have := hb.set_set hw
  rwa [e] at this

/-- The positions `ind` along `axis`, as the array API's `take_along_axis`: `ind` has as many axes as
`a`, and the two broadcast together along the other axes, to `r` (with length `1` along `axis`). The
entry of the result at `j` is the entry of `a` at `j`, broadcast, with its coordinate along `axis`
replaced by the entry of `ind` at `j`, broadcast. -/
def takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
    a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
      (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
        (takeAlongAxis_axis_lt ha hi hax) hj)))]'(
      takeAlongAxis_inBounds ha hi hax h hj)

@[simp] theorem shape_takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.takeAlongAxis ind axis r ha hi hax h).shape = r.set axis (ind.shape.getD axis 0) := rfl

theorem getElem_takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeAlongAxis ind axis r ha hi hax h).shape) :
    (a.takeAlongAxis ind axis r ha hi hax h)[j] =
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) hj)))]'(
        takeAlongAxis_inBounds ha hi hax h hj) := by
  simp [takeAlongAxis]

/-- `take_along_axis` as in NumPy: along `axis`, possibly negative, or of the flattened array if
`axis` is `none` (then `ind` must be 1-dimensional). Returns `none` where NumPy raises: arrays with
different numbers of axes, an axis out of range, shapes that do not broadcast, or an index out of
range. As NumPy, the indices are not checked when the result is empty. -/
def takeAlongAxis? (a : NDArray α) (ind : NDArray Int) (axis : Option Int) : Option (NDArray α) :=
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

/-- `takeAlongAxis?` succeeds along a valid axis, with shapes that broadcast and valid indices. -/
theorem takeAlongAxis?_eq {a : NDArray α} {ind : NDArray Int} {ax : Int} {k : Nat} {r : Shape}
    (hnd : a.ndim = ind.ndim) (hk : normalizeAxis a.ndim ax = some k)
    (hr : broadcastCombine (a.shape.set k 1) (ind.shape.set k 1) = some r)
    (h : IndicesIn ind (a.shape.getD k 0)) :
    a.takeAlongAxis? ind (some ax) = some (a.takeAlongAxis ind k r (broadcastCombine_spec hr).1
      (broadcastCombine_spec hr).2 (normalizeAxis_lt hk) h) := by
  have hlt : k < a.ndim := normalizeAxis_lt hk
  simp only [takeAlongAxis?, eq_true hnd, ↓reduceIte, hk, Option.map_some, hlt, ↓reduceDIte]
  split
  · rename_i h'; rw [hr] at h'; cases h'
  · rename_i r' h'
    rw [hr] at h'
    cases h'
    simp only [h, ↓reduceDIte]

/-- `take_along_axis` as in NumPy. Panics where NumPy raises. -/
def takeAlongAxis! (a : NDArray α) (ind : NDArray Int) (axis : Option Int := some (-1)) : NDArray α :=
  getOrPanic (a.takeAlongAxis? ind axis) "take_along_axis: invalid axis, shapes or index"

/-! ### Boolean masks -/

theorem maskIndex_inBounds {a : NDArray α} {mask : NDArray Bool}
    (h : a.shape.take mask.ndim = mask.shape) {j : List Nat}
    (hj : InBounds j ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim)) :
    InBounds ((nonzeroIndicesBy id mask)[j.headD 0]'(by
        match j, hj with
        | _ :: _, hj => exact hj.1) ++ j.tail) a.shape := by
  match j, hj with
  | k :: rest, hj =>
    have hm := List.getElem_mem (l := nonzeroIndicesBy id mask) hj.1
    obtain ⟨hin, -⟩ := (mem_nonzeroIndicesBy id mask).1 hm
    rw [← h] at hin
    rw [← List.take_append_drop mask.ndim a.shape]
    exact inBounds_append hin hj.2

/-- Boolean-mask indexing `a[mask]`, for a mask with the shape of the leading axes of `a`: the
subarrays of `a` at the positions where `mask` is true, in row-major order, along a new first axis.
The entry at `k :: j` is the entry of `a` at the `k`-th multi-index of `nonzeroIndicesBy id mask`
followed by `j`. -/
def maskIndex (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape) :
    NDArray α :=
  let idx := (nonzeroIndicesBy id mask).toArray
  ofFn ((nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim) fun j hj =>
    have hk : j.headD 0 < idx.size := by
      match j, hj with
      | _ :: _, hj => simpa [idx] using hj.1
    a[idx[j.headD 0] ++ j.tail]'(by simpa [idx] using maskIndex_inBounds h hj)

@[simp] theorem shape_maskIndex (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) :
    (a.maskIndex mask h).shape = (nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim := rfl

theorem getElem_maskIndex (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape)
    (j : List Nat) (hj : InBounds j (a.maskIndex mask h).shape) :
    (a.maskIndex mask h)[j] =
      a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          match j, hj with
          | _ :: _, hj => exact hj.1) ++ j.tail]'(maskIndex_inBounds h hj) := by
  simp [maskIndex]

/-- Boolean-mask indexing `a[mask]` as in NumPy. Returns `none` where NumPy raises: a mask with more
axes than `a`, or whose shape is not the shape of the leading axes of `a`. NumPy also accepts an axis
of length `0` of the mask along an axis of any length of `a`; the mask has no entry, and the result
none either. -/
def maskIndex? (a : NDArray α) (mask : NDArray Bool) : Option (NDArray α) :=
  if h : a.shape.take mask.ndim = mask.shape then some (a.maskIndex mask h)
  else if mask.ndim ≤ a.ndim ∧
      (List.zip (a.shape.take mask.ndim) mask.shape).all fun (n, m) => n == m || m == 0 then
    some (emptyWithShape (0 :: a.shape.drop mask.ndim) (by simp))
  else none

theorem maskIndex?_eq {a : NDArray α} {mask : NDArray Bool} (h : a.shape.take mask.ndim = mask.shape) :
    a.maskIndex? mask = some (a.maskIndex mask h) := by
  simp only [maskIndex?, h, ↓reduceDIte]

/-- Boolean-mask indexing `a[mask]` as in NumPy. Panics where NumPy raises. -/
def maskIndex! (a : NDArray α) (mask : NDArray Bool) : NDArray α :=
  getOrPanic (a.maskIndex? mask) "boolean index does not match the array"

end NDArray

end Numeric
