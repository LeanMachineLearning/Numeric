/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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
blocks.

## Assignment

NumPy's `a[mask] = v` and `a[:, …, :, ind] = v`, as functions returning the updated array: `setMask?`,
`fillMask?` (a scalar value), `setIndexArray?` and `fillIndexArray?`. The value `v` is broadcast to the
shape of the selection after NumPy's reshaping (`fancyShape?`); with repeated indices, the last write
wins, as in NumPy. On valid indices, `setMaskBy`, `fillMask`, `setIndexArray` and `fillIndexArray`
are specifications, scatters at `maskTarget` and `takeSource`; their code, in `@[csimp]` twins, writes
block by block, in place when the buffer of `a` is not shared (`scatterBlocks`,
`scatter_eq_scatterBlocks`).
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Indices -/

/-- An index along an axis of length `n`, possibly negative and then counted from the end. -/
@[expose, inline] def wrapIndex (n : Nat) (x : Int) : Nat := (if x < 0 then x + n else x).toNat

theorem wrapIndex_lt {n : Nat} {x : Int} (h1 : -(n : Int) ≤ x) (h2 : x < n) : wrapIndex n x < n := by
  unfold wrapIndex
  split <;> lia

/-- The entries of `ind` are valid indices along an axis of length `n`: `-n ≤ x < n`. -/
@[expose] def IndicesIn (ind : NDArray Int) (n : Nat) : Prop := ∀ x ∈ ind.toList, -(n : Int) ≤ x ∧ x < n

/-- Whether all the entries of `xs` lie in `[lo, hi)`. This is the specification; the code is
`allInImpl` (`allIn_eq_allInImpl`). -/
@[expose] noncomputable def allIn (xs : Array Int) (lo hi : Int) : Bool :=
  xs.toList.all fun x => decide (lo ≤ x) && decide (x < hi)

/-- `allIn`, in one loop over the entries. -/
def allInImpl (xs : Array Int) (lo hi : Int) : Bool :=
  ufold xs.size (fun i h acc => acc && (decide (lo ≤ xs[i]) && decide (xs[i] < hi))) true

theorem allInImpl_iff (xs : Array Int) (lo hi : Int) :
    allInImpl xs lo hi = true ↔ ∀ x ∈ xs.toList, lo ≤ x ∧ x < hi := by
  rw [allInImpl, ufold_eq_fold, Nat.fold_and_le_and_lt_eq_true_iff xs lo hi xs.size (Nat.le_refl _)]
  constructor
  · intro h x hx
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hx
    simpa using h i (by simpa using hi')
  · intro h i hi'
    exact h _ (by simp)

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

/-- An array of shape `s` with no entries. -/
@[expose] def NDArray.emptyWithShape {α : Type u} [Storage α] (s : Shape) (h : s.size = 0) :
    NDArray α :=
  NDArray.ofFn s fun _ hj => absurd (flatIndex_lt hj) (by rw [h]; exact Nat.not_lt_zero _)

/-! ### `take` -/

/-- The shape of `take`: the axes of `s` before `axis`, the axes of the indices `t`, then the axes of
`s` after `axis`. -/
@[expose] def takeShape (s t : Shape) (axis : Nat) : Shape := s.take axis ++ (t ++ s.drop (axis + 1))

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
  conv => rhs; rw [← List.take_append_getElem_cons_drop a.shape hax']
  exact inBounds_append h1 ⟨hw, h3⟩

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

theorem IndicesIn.wrapIndex_lt_toArray {ind : NDArray Int} {n : Nat} (h : IndicesIn ind n) {i : Nat}
    (hi : i < ind.toArray.size) : wrapIndex n ind.toArray[i] < n := by
  have hmem : ind.toArray[i] ∈ ind.toList := by simp [NDArray.toList]
  exact Numeric.wrapIndex_lt (h _ hmem).1 (h _ hmem).2

/-- `take` along an axis of length `n`. -/
def takeBy (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.shape.length) (n : Nat)
    (hn : n = a.shape[axis]) (h : IndicesIn ind n) : NDArray α :=
  a.gatherAxis axis hax ind.shape (takeShape a.shape ind.shape axis) rfl fun i hi =>
    ⟨wrapIndex n (ind.toArray[i]'(by rw [size_toArray]; exact hi)), by
      rw [← hn]; exact IndicesIn.wrapIndex_lt_toArray h _⟩

/-- The positions `ind` along `axis`, as the array API's `take` (with index arrays of any shape, as
NumPy): the entry of the result at `j` is the entry of `a` at `takeSource`, `j` with the coordinates
of `ind` replaced by the entry of `ind` they designate. This is the specification; the code is
`takeImpl` (`take_eq_takeImpl`). -/
@[expose] noncomputable def take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  a.gather (takeShape a.shape ind.shape axis) (takeSource (a.shape.getD axis 0) ind axis)
    fun _ hj => inBounds_takeSource hax h hj

/-- `take`, with each output row of the axes after `axis` copied as a contiguous block. -/
def takeImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  a.takeBy ind axis hax (a.shape.getD axis 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some]) h

@[simp] theorem shape_takeImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.takeImpl ind axis hax h).shape = takeShape a.shape ind.shape axis := by
  unfold takeImpl takeBy
  exact shape_gatherAxis ..

theorem getElem_takeImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeImpl ind axis hax h).shape) :
    (a.takeImpl ind axis hax h)[j] =
      a[j.take axis ++ wrapIndex (a.shape.getD axis 0)
          (ind[(j.drop axis).take ind.ndim]'(takeShape_parts hax (by simpa using hj)).2.1) ::
        j.drop (axis + ind.ndim)]'(take_inBounds hax h (by simpa using hj)
          (takeShape_parts hax (by simpa using hj)).2.1) := by
  have hax' : axis < a.shape.length := hax
  have hn : a.shape.getD axis 0 = a.shape[axis] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some]
  have e : a.takeImpl ind axis hax h = a.takeBy ind axis hax' (a.shape.getD axis 0) hn h := rfl
  rw [getElem_of_eq e]
  refine (getElem_gatherAxis a axis hax' ind.shape _ rfl _ j _).trans ?_
  refine getElem_congr ?_ _
  simp only [ndim, getElem_eq_toArray]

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

/-- The buffer of `takeAlongSame`: the source `src` is read as `P` slabs of `N * B` entries, the
indices `ind` and the result as `P` slabs of `M * B` entries. Entry `(p * M + i) * B + b` of the
result is the entry of `src` at `p * (N * B) + x * B + b`, where `x` is entry `(p * M + i) * B + b`
of `ind`, wrapped. The slab base and the row start are computed once per slab and per row. -/
@[inline] def takeAlongBuf (src : Storage.Buf α) (ind : Array Int) (P M B N : Nat)
    (hind : ind.size = P * (M * B)) (hsrc : P * (N * B) ≤ Storage.size src)
    (hw : ∀ k (hk : k < ind.size), wrapIndex N ind[k] < N) : Storage.Buf α :=
  if hB : B = 1 then
    -- Rows of single entries: two loops instead of three.
    ufold P (fun p hp acc =>
      let base := p * N
      let k0 := p * M
      ufold M (fun i hi acc =>
        Storage.push acc (Storage.get src
          (base + wrapIndex N (ind[k0 + i]'(by
            rw [hind, hB]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this)))
          (by
            have := Nat.mul_mul_add_mul_add_lt_mul_mul (B := 1) hp (hw (p * M + i) (by
              rw [hind, hB]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this))
              Nat.one_pos
            subst hB
            simp only [Nat.mul_one, Nat.add_zero] at this hsrc
            exact Nat.lt_of_lt_of_le this hsrc))) acc)
      (Storage.empty (P * (M * B)))
  else
  ufold P (fun p hp acc =>
    let base := p * (N * B)
    ufold M (fun i hi acc =>
      let k0 := (p * M + i) * B
      ufold B (fun b hb acc =>
        Storage.push acc (Storage.get src
          (base + wrapIndex N (ind[k0 + b]'(by rw [hind]; exact Nat.mul_add_mul_add_lt_mul_mul' hp hi hb)) * B + b)
          (Nat.lt_of_lt_of_le (Nat.mul_mul_add_mul_add_lt_mul_mul hp (hw _ _) hb) hsrc))) acc) acc)
    (Storage.empty (P * (M * B)))

theorem toArray_takeAlongBuf (src : Storage.Buf α) (ind : Array Int) (P M B N : Nat)
    (hind : ind.size = P * (M * B)) (hsrc : P * (N * B) ≤ Storage.size src)
    (hw : ∀ k (hk : k < ind.size), wrapIndex N ind[k] < N) :
    Storage.toArray (takeAlongBuf src ind P M B N hind hsrc hw) =
      Array.ofFn (fun k : Fin (P * (M * B)) =>
        (Storage.toArray src)[k / (M * B) * (N * B) + wrapIndex N (ind[k.val]'(by rw [hind]; exact k.isLt)) * B + k % B]'(by
          rw [← Storage.size_eq]
          have hk := k.isLt
          have h1 := Nat.div_lt_of_lt_mul' hk
          have h2 := Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul hk)
          have := Nat.mul_mul_add_mul_add_lt_mul_mul h1 (hw k (by rw [hind]; exact hk)) h2
          rw [Nat.mod_mul_left_mod] at this
          lia)) := by
  unfold takeAlongBuf
  split
  · rename_i hB
    subst hB
    simp only [ufold_eq_fold]
    rw [Storage.toArray_fold_chunks (K := M) P _ (fun p hp i hi =>
      (Storage.toArray src)[p * N + wrapIndex N (ind[p * M + i]'(by
          rw [hind]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this))]'(by
        rw [← Storage.size_eq]
        have := Nat.mul_mul_add_mul_add_lt_mul_mul (B := 1) hp (hw _ (by
          rw [hind]; have := Nat.mul_add_mul_add_lt_mul_mul' (B := 1) hp hi Nat.one_pos; simpa using this))
          Nat.one_pos
        simp only [Nat.mul_one, Nat.add_zero] at this hsrc
        exact Nat.lt_of_lt_of_le this hsrc))]
    · apply Array.ext (by simp)
      intro k h₁ h₂
      have hk : k < P * M := by simpa using h₁
      simp only [Array.getElem_ofFn, Storage.toArray_empty, Array.empty_append, Nat.mul_one,
        Nat.mod_one, Nat.add_zero, Nat.div_add_mod']
    · intro p hp acc
      simp only [Storage.get_eq']
      exact Storage.toArray_fold_push' M _ acc
  simp only [ufold_eq_fold]
  rw [Storage.toArray_fold_chunks (K := M * B) P _ (fun p hp r hr =>
    (Storage.toArray src)[p * (N * B) + wrapIndex N (ind[p * (M * B) + r]'(by
        rw [hind]
        have := Nat.mul_add_add_le_of_mul_le (o := r) (len := 1) (Nat.le_refl (P * (M * B))) hp (by lia)
        generalize p * (M * B) = x at *
        lia)) * B + r % B]'(by
      rw [← Storage.size_eq]
      have := Nat.mul_mul_add_mul_add_lt_mul_mul hp (hw (p * (M * B) + r) (by
        rw [hind]
        have := Nat.mul_add_add_le_of_mul_le (o := r) (len := 1) (Nat.le_refl (P * (M * B))) hp (by lia)
        generalize p * (M * B) = x at *
        lia)) (Nat.mod_lt r (Nat.pos_of_ne_zero (n := B) (by rintro rfl; simp at hr)))
      exact Nat.lt_of_lt_of_le this hsrc))]
  · apply Array.ext (by simp)
    intro k h₁ h₂
    have hk : k < P * (M * B) := by simpa using h₁
    simp only [Array.getElem_ofFn, Storage.toArray_empty, Array.empty_append]
    have e1 : k / (M * B) * (M * B) + k % (M * B) = k := Nat.div_add_mod' k (M * B)
    have e2 : k % (M * B) % B = k % B := Nat.mod_mul_left_mod k M B
    simp only [e1, e2]
  · intro p hp acc
    rw [Storage.toArray_fold_chunks (K := B) M _ (fun i hi b hb =>
      (Storage.toArray src)[p * (N * B) + wrapIndex N (ind[(p * M + i) * B + b]'(by
          rw [hind]; exact Nat.mul_add_mul_add_lt_mul_mul' hp hi hb)) * B + b]'(by
        rw [← Storage.size_eq]
        have := Nat.mul_mul_add_mul_add_lt_mul_mul hp (hw _ (by rw [hind]; exact Nat.mul_add_mul_add_lt_mul_mul' hp hi hb)) hb
        lia))]
    · congr 1
      apply Array.ext (by simp)
      intro r h₁ h₂
      have hr : r < M * B := by simpa using h₁
      have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
      simp only [Array.getElem_ofFn]
      have e1 : (p * M + r / B) * B + r % B = p * (M * B) + r := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.div_add_mod']
      simp only [e1]
    · intro i hi acc
      simp only [Storage.get_eq']
      exact Storage.toArray_fold_push' B _ acc

/-- `take_along_axis` for arrays read as `P` slabs of `N * B` entries (`a`) and of `M * B` entries
(`ind`, and the result): see `takeAlongBuf`. -/
def takeAlongSame (a : NDArray α) (ind : NDArray Int) (t : Shape) (P M B N : Nat)
    (ht : t.size = P * (M * B)) (hind : ind.shape.size = P * (M * B))
    (ha : a.shape.size = P * (N * B)) (h : IndicesIn ind N) : NDArray α where
  shape := t
  buf := takeAlongBuf a.buf ind.toArray P M B N (by rw [size_toArray, hind])
    (by rw [a.size_buf, ha]; exact Nat.le_refl _) fun k hk => IndicesIn.wrapIndex_lt_toArray h hk
  size_buf := by
    rw [Storage.size_eq, toArray_takeAlongBuf, Array.size_ofFn, ht]

theorem shape_eq_set_of_set {s r : Shape} {axis : Nat} (hax : axis < s.length) (h : s.set axis 1 = r) :
    s = r.set axis (s.getD axis 0) := by
  rw [← h, List.set_set, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some,
    List.set_getElem_self]

theorem takeAlong_size {s r : Shape} {axis : Nat} (hax : axis < s.length) (h : s.set axis 1 = r) :
    s.size = Shape.size (r.take axis) * (s.getD axis 0 * Shape.size (r.drop (axis + 1))) := by
  conv => lhs; rw [shape_eq_set_of_set hax h]
  rw [size_set_of_lt (by rw [← h, List.length_set]; exact hax)]

theorem takeAlong_ind_lt {a : NDArray α} {ind : NDArray Int} {axis : Nat} {r : Shape}
    (hax : axis < a.ndim) (hs : a.shape.set axis 1 = r ∧ ind.shape.set axis 1 = r) :
    axis < ind.shape.length := by
  have h1 := congrArg List.length hs.1
  have h2 := congrArg List.length hs.2
  simp only [List.length_set] at h1 h2
  simp only [ndim] at hax
  lia

@[simp] theorem shape_takeAlongSame (a : NDArray α) (ind : NDArray Int) (t : Shape) (P M B N : Nat)
    (ht : t.size = P * (M * B)) (hind : ind.shape.size = P * (M * B))
    (ha : a.shape.size = P * (N * B)) (h : IndicesIn ind N) :
    (a.takeAlongSame ind t P M B N ht hind ha h).shape = t := by rfl

theorem getElem_toArray_takeAlongSame (a : NDArray α) (ind : NDArray Int) (t : Shape) (P M B N : Nat)
    (ht : t.size = P * (M * B)) (hind : ind.shape.size = P * (M * B))
    (ha : a.shape.size = P * (N * B)) (h : IndicesIn ind N) (k : Nat)
    (hk : k < (a.takeAlongSame ind t P M B N ht hind ha h).toArray.size) :
    (a.takeAlongSame ind t P M B N ht hind ha h).toArray[k] =
      a.toArray[k / (M * B) * (N * B) + wrapIndex N (ind.toArray[k]'(by
          rw [size_toArray, hind]; simpa [ht] using hk)) * B + k % B]'(by
        rw [size_toArray, ha]
        have hk' : k < P * (M * B) := by simpa [ht] using hk
        have h1 := Nat.div_lt_of_lt_mul' hk'
        have h2 := Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul hk')
        have := Nat.mul_mul_add_mul_add_lt_mul_mul h1 (IndicesIn.wrapIndex_lt_toArray h (i := k) (by
          rw [size_toArray, hind]; exact hk')) h2
        rw [Nat.mod_mul_left_mod] at this
        exact this) := by
  unfold takeAlongSame
  simp only [NDArray.toArray, toArray_takeAlongBuf, Array.getElem_ofFn]

theorem broadcastIndexAux_of_inBounds : {s : Shape} → {j : List Nat} → InBounds j s →
    broadcastIndexAux s j = j
  | [], [], _ => rfl
  | n :: s, x :: js, h => by
    simp only [broadcastIndexAux, List.cons.injEq]
    refine ⟨?_, broadcastIndexAux_of_inBounds h.2⟩
    split
    · have := h.1; lia
    · rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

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

/-- `takeAlongAxis`: when `a` and `ind` have the same shape outside `axis`, no broadcasting is needed
and the result is computed slab by slab (`takeAlongSame`). -/
def takeAlongAxisImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  if hs : a.shape.set axis 1 = r ∧ ind.shape.set axis 1 = r then
    a.takeAlongSame ind (r.set axis (ind.shape.getD axis 0)) (Shape.size (r.take axis))
      (ind.shape.getD axis 0) (Shape.size (r.drop (axis + 1))) (a.shape.getD axis 0)
      (by
        rw [size_set_of_lt (by rw [← hs.2, List.length_set]; exact takeAlong_ind_lt hax hs)])
      (takeAlong_size (takeAlong_ind_lt hax hs) hs.2) (takeAlong_size hax hs.1) h
  else
    ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) hj)))]'(
        takeAlongAxis_inBounds ha hi hax h hj)

@[simp] theorem shape_takeAlongAxisImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) :
    (a.takeAlongAxisImpl ind axis r ha hi hax h).shape = r.set axis (ind.shape.getD axis 0) := by
  unfold takeAlongAxisImpl
  split <;> rfl

theorem getElem_takeAlongAxisImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
    (ha : BroadcastCompat (a.shape.set axis 1) r) (hi : BroadcastCompat (ind.shape.set axis 1) r)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (j : List Nat)
    (hj : InBounds j (a.takeAlongAxisImpl ind axis r ha hi hax h).shape) :
    (a.takeAlongAxisImpl ind axis r ha hi hax h)[j] =
      a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
        (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
          (takeAlongAxis_axis_lt ha hi hax) (by simpa using hj))))]'(
        takeAlongAxis_inBounds ha hi hax h (by simpa using hj)) := by
  have hj' : InBounds j (r.set axis (ind.shape.getD axis 0)) := by simpa using hj
  by_cases hs : a.shape.set axis 1 = r ∧ ind.shape.set axis 1 = r
  · have hax' : axis < a.shape.length := hax
    have hai := takeAlong_ind_lt hax hs
    have har : axis < r.length := by rw [← hs.1, List.length_set]; exact hax'
    have hjl : j.length = r.length := by rw [hj'.length_eq, List.length_set]
    have hjax : axis < j.length := by lia
    have e : a.takeAlongAxisImpl ind axis r ha hi hax h = a.takeAlongSame ind
        (r.set axis (ind.shape.getD axis 0)) (Shape.size (r.take axis)) (ind.shape.getD axis 0)
        (Shape.size (r.drop (axis + 1))) (a.shape.getD axis 0)
        (by rw [size_set_of_lt har]) (takeAlong_size hai hs.2) (takeAlong_size hax' hs.1) h := by
      unfold takeAlongAxisImpl
      simp only [hs, and_self, ↓reduceDIte]
    obtain ⟨hp, hb⟩ := hj'.take_drop_of_set har
    have hjk : j[axis] < ind.shape.getD axis 0 := by
      have := hj'.getElem_lt axis hjax
      simpa using this
    have hk : flatIndex (r.set axis (ind.shape.getD axis 0)) j =
        flatIndex (r.take axis) (j.take axis) * (ind.shape.getD axis 0 * Shape.size (r.drop (axis + 1))) +
          (j[axis] * Shape.size (r.drop (axis + 1)) + flatIndex (r.drop (axis + 1)) (j.drop (axis + 1))) := by
      conv => lhs; rw [← List.set_getElem_self (as := j) hjax]
      rw [flatIndex_set_set har hjl, Nat.add_assoc]
    have hind : ind.shape = r.set axis (ind.shape.getD axis 0) := shape_eq_set_of_set hai hs.2
    have hsha : a.shape = r.set axis (a.shape.getD axis 0) := shape_eq_set_of_set hax' hs.1
    have hiv : ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
        (takeAlongAxis_axis_lt ha hi hax) hj') =
        ind.toArray[flatIndex (r.set axis (ind.shape.getD axis 0)) j]'(by
          rw [size_toArray]; conv => rhs; rw [hind]
          exact flatIndex_lt hj') := by
      rw [getElem_eq_toArray]
      congr 1
      rw [broadcastIndexAux_of_inBounds (by rw [hind]; exact hj')]
      conv => lhs; rw [hind]
    have hB : j[axis] * Shape.size (r.drop (axis + 1)) + flatIndex (r.drop (axis + 1)) (j.drop (axis + 1)) <
        ind.shape.getD axis 0 * Shape.size (r.drop (axis + 1)) := by
      have := Nat.mul_add_le_mul_of_lt (n := Shape.size (r.drop (axis + 1))) hjk
      have := flatIndex_lt hb
      lia
    rw [getElem_of_eq e, getElem_eq_toArray, getElem_eq_toArray, getElem_toArray_takeAlongSame]
    congr 1
    simp only [shape_takeAlongSame]
    rw [hiv]
    generalize wrapIndex (a.shape.getD axis 0) (ind.toArray[flatIndex (r.set axis (ind.shape.getD axis 0)) j]'(by
      rw [size_toArray]; conv => rhs; rw [hind]
      exact flatIndex_lt hj')) = x
    have e3 : flatIndex (r.set axis (ind.shape.getD axis 0)) j =
        (flatIndex (r.take axis) (j.take axis) * ind.shape.getD axis 0 + j[axis]) *
          Shape.size (r.drop (axis + 1)) + flatIndex (r.drop (axis + 1)) (j.drop (axis + 1)) := by
      rw [hk, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hk, Nat.mul_add_div_of_lt hB, ← hk, e3, Nat.mul_add_mod_of_lt (flatIndex_lt hb)]
    rw [broadcastIndexAux_of_inBounds (s := a.shape.set axis 1) (by
      have := hj'.set (k := axis) (x := 0) (n := 1) (by lia)
      rwa [List.set_set, ← hs.1, List.set_set] at this), List.set_set]
    conv => rhs; rw [hsha]
    rw [flatIndex_set_set har hjl, Nat.add_assoc]
  · have e : a.takeAlongAxisImpl ind axis r ha hi hax h = ofFn (r.set axis (ind.shape.getD axis 0)) fun j hj =>
        a[(broadcastIndexAux (a.shape.set axis 1) (j.set axis 0)).set axis
          (wrapIndex (a.shape.getD axis 0) (ind[broadcastIndexAux ind.shape j]'(takeAlongAxis_inBounds_ind hi
            (takeAlongAxis_axis_lt ha hi hax) hj)))]'(takeAlongAxis_inBounds ha hi hax h hj) := by
      unfold takeAlongAxisImpl
      simp only [hs, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_ofFn]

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

/-- The row-major positions of the entries of `mask` that are `true`, in increasing order. This is
the specification; the code is `maskPositionsImpl` (`maskPositions_eq_maskPositionsImpl`). -/
@[expose] noncomputable def maskPositions (mask : NDArray Bool) : Array Nat :=
  ((mask.toList.zipIdx.filter (·.1)).map (·.2)).toArray

/-- `maskPositions`, in one loop over the entries of the mask. -/
def maskPositionsImpl (mask : NDArray Bool) : Array Nat :=
  ufold mask.shape.size (fun i hi acc =>
    if mask.toArray[i]'(by rw [size_toArray]; exact hi) then acc.push i else acc)
    (Array.emptyWithCapacity mask.shape.size)

theorem toList_maskPositionsImpl (mask : NDArray Bool) :
    (maskPositionsImpl mask).toList = ((mask.toList.zipIdx.filter (·.1)).map (·.2)) := by
  have := Nat.toList_fold_ite_push mask.toArray mask.shape.size (by simp)
  rw [List.take_of_length_le (by simp)] at this
  simp only [maskPositionsImpl, ufold_eq_fold, NDArray.toList, Array.emptyWithCapacity_eq]
  exact this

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

/-- Boolean-mask indexing with the positions `pos` of the `true` entries of the mask, for the subarrays
of `B` entries. -/
def maskIndexBy (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape)
    (pos : Array Nat) (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size) (B : Nat)
    (hB : B = Shape.size (a.shape.drop mask.ndim)) : NDArray α :=
  a.gatherMid (pos.size :: a.shape.drop mask.ndim) 1 pos.size B a.shape.size (by simp [hB])
    (by lia) fun k hk => ⟨pos[k] * B, by
      have e : a.shape.size = mask.shape.size * B := by
        rw [hB, ← h, ← size_append, List.take_append_drop]
      rw [e]
      exact Nat.mul_add_le_mul_of_lt (hpos k hk)⟩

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

/-- `maskIndex`, with each subarray copied as a contiguous block. -/
def maskIndexImpl (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape) :
    NDArray α :=
  a.maskIndexBy mask h (maskPositions mask) (maskPositions_lt mask)
    (Shape.size (a.shape.drop mask.ndim)) rfl

@[simp] theorem shape_maskIndexImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) :
    (a.maskIndexImpl mask h).shape = (nonzeroIndicesBy id mask).length :: a.shape.drop mask.ndim := by
  show (maskPositions mask).size :: _ = _
  rw [size_maskPositions]

theorem getElem_maskIndexImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (j : List Nat)
    (hj : InBounds j (a.maskIndexImpl mask h).shape) :
    (a.maskIndexImpl mask h)[j] =
      a[(nonzeroIndicesBy id mask)[j.headD 0]'(by
          match j, hj with
          | _ :: _, hj => exact Nat.lt_of_lt_of_eq hj.1 (size_maskPositions mask)) ++ j.tail]'(
        maskIndex_inBounds h (by simpa using hj)) := by
  match j, hj with
  | k :: rest, hj =>
    have hk : k < (maskPositions mask).size := hj.1
    have hrest : InBounds rest (a.shape.drop mask.ndim) := hj.2
    have hpos := maskPositions_lt mask k hk
    have hsplit : mask.shape ++ a.shape.drop mask.ndim = a.shape := by
      rw [← h, List.take_append_drop]
    have hidx : (nonzeroIndicesBy id mask)[k]'(Nat.lt_of_lt_of_eq hk (size_maskPositions mask)) =
        unflattenIndex mask.shape (maskPositions mask)[k] := by
      simp only [nonzeroIndicesBy_eq_maskPositions, List.getElem_map, Array.getElem_toList]
    have e1 : flatIndex (a.maskIndexImpl mask h).shape (k :: rest) =
        (0 * (maskPositions mask).size + k) * Shape.size (a.shape.drop mask.ndim) +
          flatIndex (a.shape.drop mask.ndim) rest := by
      rw [shape_maskIndexImpl, flatIndex_cons_cons]
      simp
    have e2 : flatIndex a.shape (unflattenIndex mask.shape (maskPositions mask)[k] ++ rest) =
        0 * a.shape.size + (maskPositions mask)[k] * Shape.size (a.shape.drop mask.ndim) +
          flatIndex (a.shape.drop mask.ndim) rest := by
      conv => lhs; rw [← hsplit]
      rw [flatIndex_append (by simp), flatIndex_unflattenIndex hpos]
      simp
    rw [getElem_eq_toArray, getElem_eq_toArray]
    simp only [List.headD_cons, List.tail_cons, hidx, e1, e2]
    unfold maskIndexImpl maskIndexBy
    exact getElem_toArray_gatherMid _ _ _ _ _ _ _ _ _ (by lia) hk (flatIndex_lt hrest) _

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

/-- Writes, for each block `q < Q` and each `l < R`, the entry `val q l` at the position
`blk q * R + l` of `a`, whose entries are read as `C` blocks of `R` entries. Blocks are written in
order; when two writes go to the same position, the last one stays. In place when the buffer of `a`
is not shared. -/
@[inline] def scatterBlocks (a : NDArray α) (C Q R : Nat) (hC : a.shape.size = C * R)
    (blk : (q : Nat) → q < Q → {c : Nat // c < C}) (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) :
    NDArray α where
  shape := a.shape
  buf := Storage.scatterRows Q R (fun q hq => (blk q hq, (⟨q, hq⟩ : Fin Q)))
    (fun r l _ => r.1.1 * R + l) (fun r l hl => val r.2.1 r.2.2 l hl) a.buf
    (fun q hq l hl => by
      have := Nat.mul_add_lt_mul_of_lt_of_lt' (blk q hq).2 hl
      rw [a.size_buf, hC]; exact this)
  size_buf := by rw [Storage.size_scatterRows, a.size_buf]

@[simp] theorem shape_scatterBlocks (a : NDArray α) (C Q R : Nat) (hC : a.shape.size = C * R)
    (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) :
    (a.scatterBlocks C Q R hC blk val).shape = a.shape := by rfl

/-- `scatterBlocks` writes the values block by block, in order. -/
theorem toArray_scatterBlocks (a : NDArray α) (C Q R : Nat) (hC : a.shape.size = C * R)
    (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) :
    (a.scatterBlocks C Q R hC blk val).toArray = Nat.fold (Q * R) (fun k hk acc =>
      acc.setIfInBounds ((blk (k / R) (Nat.div_lt_of_lt_mul' hk)).1 * R + k % R)
        (val (k / R) (Nat.div_lt_of_lt_mul' hk) (k % R) (Nat.mod_lt_of_lt_mul hk)))
      a.toArray := by
  simp only [toArray, scatterBlocks, Storage.toArray_scatterRows]

/-- A `scatter` whose writes are those of `scatterBlocks`, in the same order: the entry `q * R + l` of
the selection `t`, in row-major order, writes `val q l` at the position `blk q * R + l`. -/
theorem scatter_eq_scatterBlocks (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α)
    (C Q R : Nat) (hC : a.shape.size = C * R) (blk : (q : Nat) → q < Q → {c : Nat // c < C})
    (val : (q : Nat) → q < Q → (l : Nat) → l < R → α) (ht : Shape.size t = Q * R)
    (hpos : ∀ q (hq : q < Q) l, l < R →
      flatIndex a.shape (g (unflattenIndex t (q * R + l))) = (blk q hq).1 * R + l)
    (hval : ∀ q (hq : q < Q) l (hl : l < R) (hj : InBounds (unflattenIndex t (q * R + l)) t),
      f (unflattenIndex t (q * R + l)) hj = val q hq l hl) :
    a.scatter t g hg f = a.scatterBlocks C Q R hC blk val := by
  refine ext_iff'.2 ⟨rfl, ?_⟩
  rw [toArray_scatter, toArray_scatterBlocks, Nat.fold_congr ht]
  congr 1
  funext k hk acc
  have e : k / R * R + k % R = k := Nat.div_add_mod' k R
  have hq := Nat.div_lt_of_lt_mul' hk
  have hl := Nat.mod_lt_of_lt_mul hk
  have h1 := hpos (k / R) hq (k % R) hl
  rw [e] at h1
  rw [h1]
  congr 1
  exact (apply_congr f (congrArg (unflattenIndex t) e.symm) _).trans (hval _ hq _ hl _)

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

theorem mask_size_eq {a : NDArray α} {mask : NDArray Bool} (h : a.shape.take mask.ndim = mask.shape) :
    a.shape.size = mask.shape.size * Shape.size (a.shape.drop mask.ndim) := by
  rw [← h, ← size_append, List.take_append_drop]

/-- Writes `val k l` at entry `l` of the `k`-th subarray of `a` selected by `mask`, for the positions
`pos` of the true entries of the mask. -/
@[inline] def scatterMask (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (pos : Array Nat)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size)
    (val : (k : Nat) → k < pos.size → (l : Nat) → l < Shape.size (a.shape.drop mask.ndim) → α) :
    NDArray α :=
  a.scatterBlocks mask.shape.size pos.size (Shape.size (a.shape.drop mask.ndim)) (mask_size_eq h)
    (fun k hk => ⟨pos[k], hpos k hk⟩) val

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

/-- `setMaskBy`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def setMaskByImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (pos : Array Nat)
    (hpos : ∀ i (hi : i < pos.size), pos[i] < mask.shape.size) (v : NDArray α)
    (hv : BroadcastsTo v.shape (pos.size :: a.shape.drop mask.ndim)) : NDArray α :=
  if h1 : v.shape.size = 1 then
    -- A single value: no broadcasting.
    let x := Storage.get v.buf 0 (by rw [v.size_buf, h1]; exact Nat.one_pos)
    a.scatterMask mask h pos hpos fun _ _ _ _ => x
  else
    let vb := v.broadcastIfNeeded (pos.size :: a.shape.drop mask.ndim) hv
    let R := Shape.size (a.shape.drop mask.ndim)
    a.scatterMask mask h pos hpos fun k hk l hl =>
      Storage.get vb.buf (k * R + l) (by
        rw [vb.size_buf, shape_broadcastIfNeeded, size_cons]
        exact Nat.mul_add_lt_mul_of_lt_of_lt' hk hl)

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

/-- `fillMask`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def fillMaskImpl (a : NDArray α) (mask : NDArray Bool)
    (h : a.shape.take mask.ndim = mask.shape) (x : α) : NDArray α :=
  a.scatterMask mask h (maskPositions mask) (maskPositions_lt mask) fun _ _ _ _ => x

/-- The code of `fillMask` computes `fillMask`. -/
@[csimp] theorem fillMask_eq_fillMaskImpl : @fillMask = @fillMaskImpl := by
  funext α _ a mask h x
  unfold fillMaskImpl scatterMask
  exact scatter_eq_scatterBlocks _ _ _ _ _ _ _ _ _ _ _ (size_cons ..)
    (fun q hq l hl => flatIndex_maskTarget h (maskPositions_lt mask) hq hl) fun _ _ _ _ _ => rfl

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

theorem indexArray_size_eq {a : NDArray α} {axis : Nat} (hax : axis < a.ndim) :
    a.shape.size = (Shape.size (a.shape.take axis) * a.shape.getD axis 0) *
      Shape.size (a.shape.drop (axis + 1)) := by
  have hax' : axis < a.shape.length := hax
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax', Option.getD_some, Nat.mul_assoc,
    size_take_mul_drop hax']

/-- Writes `val q l` at the entries `l` of the blocks of `a` selected by `ind` along `axis`, block
`q = p * M + m` being the block of the `p`-th position of the axes before `axis` and of the entry `m`
of `ind`, in row-major order. -/
@[inline] def scatterAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0))
    (val : (q : Nat) → q < Shape.size (a.shape.take axis) * ind.shape.size → (l : Nat) →
      l < Shape.size (a.shape.drop (axis + 1)) → α) : NDArray α :=
  let n := a.shape.getD axis 0
  let M := ind.shape.size
  a.scatterBlocks (Shape.size (a.shape.take axis) * n) (Shape.size (a.shape.take axis) * M)
    (Shape.size (a.shape.drop (axis + 1))) (indexArray_size_eq hax)
    (fun q hq => ⟨q / M * n + wrapIndex n (ind.toArray[q % M]'(by
        rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)), by
      have h1 := Nat.div_lt_of_lt_mul' hq
      have h2 := IndicesIn.wrapIndex_lt_toArray h (i := q % M) (by
        rw [size_toArray]; exact Nat.mod_lt_of_lt_mul hq)
      exact Nat.mul_add_lt_mul_of_lt_of_lt' h1 h2⟩)
    val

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

/-- `setIndexArray`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def setIndexArrayImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (v : NDArray α)
    (hv : BroadcastsTo v.shape (takeShape a.shape ind.shape axis)) : NDArray α :=
  if h1 : v.shape.size = 1 then
    -- A single value: no broadcasting.
    let x := Storage.get v.buf 0 (by rw [v.size_buf, h1]; exact Nat.one_pos)
    a.scatterAxis ind axis hax h fun _ _ _ _ => x
  else
    let vb := v.broadcastIfNeeded (takeShape a.shape ind.shape axis) hv
    let R := Shape.size (a.shape.drop (axis + 1))
    a.scatterAxis ind axis hax h fun q hq l hl =>
      Storage.get vb.buf (q * R + l) (by
        rw [vb.size_buf, shape_broadcastIfNeeded, takeShape, size_append, size_append,
          ← Nat.mul_assoc]
        exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl)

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

/-- `fillIndexArray`, block by block, in place when the buffer of `a` is not shared. -/
@[specialize] def fillIndexArrayImpl (a : NDArray α) (ind : NDArray Int) (axis : Nat)
    (hax : axis < a.ndim) (h : IndicesIn ind (a.shape.getD axis 0)) (x : α) : NDArray α :=
  a.scatterAxis ind axis hax h fun _ _ _ _ => x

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
