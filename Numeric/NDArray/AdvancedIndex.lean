/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
public import Numeric.Spec.NDArray.Search
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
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
multi-index. Integer indices may be negative, and then count from the end of the axis (`wrapIndex`).
-/

public section

universe u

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

/-- Whether all the entries of `xs` lie in `[lo, hi)`, in one loop over the entries. -/
@[expose] def allIn (xs : Array Int) (lo hi : Int) : Bool :=
  ufold xs.size (fun i h acc => acc && (decide (lo ≤ xs[i]) && decide (xs[i] < hi))) true

theorem fold_allIn (xs : Array Int) (lo hi : Int) : ∀ (k : Nat) (hk : k ≤ xs.size),
    Nat.fold k (fun i h acc => acc && (decide (lo ≤ xs[i]'(by lia)) && decide (xs[i]'(by lia) < hi))) true
      = true ↔ ∀ i (hi' : i < k), lo ≤ xs[i]'(by lia) ∧ xs[i]'(by lia) < hi
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.fold_succ, Bool.and_eq_true, fold_allIn xs lo hi k (by lia)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi'
      by_cases hik : i < k
      · exact h1 i hik
      · have : i = k := by lia
        subst this
        exact h2
    · intro h
      exact ⟨fun i hi' => h i (by lia), h k (by lia)⟩

theorem allIn_iff (xs : Array Int) (lo hi : Int) :
    allIn xs lo hi = true ↔ ∀ x ∈ xs.toList, lo ≤ x ∧ x < hi := by
  rw [allIn, ufold_eq_fold, fold_allIn xs lo hi xs.size (Nat.le_refl _)]
  constructor
  · intro h x hx
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hx
    simpa using h i (by simpa using hi')
  · intro h i hi'
    exact h _ (by simp)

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
def NDArray.emptyWithShape {α : Type u} [Storage α] (s : Shape) (h : s.size = 0) : NDArray α :=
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
  conv => rhs; rw [← take_append_getElem_cons_drop a.shape hax']
  exact inBounds_append h1 ⟨hw, h3⟩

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
NumPy): the entry of the result at `j` is the entry of `a` at `j` with the coordinates of `ind`
replaced by the entry of `ind` they designate. Each output row of the axes after `axis` is copied
as a contiguous block. -/
def take (a : NDArray α) (ind : NDArray Int) (axis : Nat) (hax : axis < a.ndim)
    (h : IndicesIn ind (a.shape.getD axis 0)) : NDArray α :=
  a.takeBy ind axis hax (a.shape.getD axis 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some]) h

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

theorem takeAlongSame_bound {P N B p x b : Nat} (hp : p < P) (hx : x < N) (hb : b < B) :
    p * (N * B) + x * B + b < P * (N * B) := by
  have h1 := gatherAxis_off_bound (B := B) hx
  have h2 := slab_bound (o := x * B + b) (len := 1) (Nat.le_refl (P * (N * B))) hp (by lia)
  lia

theorem takeAlongBuf_ind_lt {P M B p i b : Nat} (hp : p < P) (hi : i < M) (hb : b < B) :
    (p * M + i) * B + b < P * (M * B) := by
  have := takeAlongSame_bound (N := M) hp hi hb
  rw [Nat.add_mul, Nat.mul_assoc]
  lia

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
            rw [hind, hB]; have := takeAlongBuf_ind_lt (B := 1) hp hi Nat.one_pos; simpa using this)))
          (by
            have := takeAlongSame_bound (B := 1) hp (hw (p * M + i) (by
              rw [hind, hB]; have := takeAlongBuf_ind_lt (B := 1) hp hi Nat.one_pos; simpa using this))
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
          (base + wrapIndex N (ind[k0 + b]'(by rw [hind]; exact takeAlongBuf_ind_lt hp hi hb)) * B + b)
          (Nat.lt_of_lt_of_le (takeAlongSame_bound hp (hw _ _) hb) hsrc))) acc) acc)
    (Storage.empty (P * (M * B)))

theorem toArray_takeAlongBuf (src : Storage.Buf α) (ind : Array Int) (P M B N : Nat)
    (hind : ind.size = P * (M * B)) (hsrc : P * (N * B) ≤ Storage.size src)
    (hw : ∀ k (hk : k < ind.size), wrapIndex N ind[k] < N) :
    Storage.toArray (takeAlongBuf src ind P M B N hind hsrc hw) =
      Array.ofFn (fun k : Fin (P * (M * B)) =>
        (Storage.toArray src)[k / (M * B) * (N * B) + wrapIndex N (ind[k.val]'(by rw [hind]; exact k.isLt)) * B + k % B]'(by
          rw [← Storage.size_eq]
          have hk := k.isLt
          have h1 := Storage.div_lt_of_lt_mul' hk
          have h2 := Storage.mod_lt_of_lt_mul' (Storage.mod_lt_of_lt_mul' hk)
          have := takeAlongSame_bound h1 (hw k (by rw [hind]; exact hk)) h2
          rw [Nat.mod_mul_left_mod] at this
          lia)) := by
  unfold takeAlongBuf
  split
  · rename_i hB
    subst hB
    simp only [ufold_eq_fold]
    rw [Storage.toArray_fold_chunks (K := M) P _ (fun p hp i hi =>
      (Storage.toArray src)[p * N + wrapIndex N (ind[p * M + i]'(by
          rw [hind]; have := takeAlongBuf_ind_lt (B := 1) hp hi Nat.one_pos; simpa using this))]'(by
        rw [← Storage.size_eq]
        have := takeAlongSame_bound (B := 1) hp (hw _ (by
          rw [hind]; have := takeAlongBuf_ind_lt (B := 1) hp hi Nat.one_pos; simpa using this))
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
        have := slab_bound (o := r) (len := 1) (Nat.le_refl (P * (M * B))) hp (by lia)
        generalize p * (M * B) = x at *
        lia)) * B + r % B]'(by
      rw [← Storage.size_eq]
      have := takeAlongSame_bound hp (hw (p * (M * B) + r) (by
        rw [hind]
        have := slab_bound (o := r) (len := 1) (Nat.le_refl (P * (M * B))) hp (by lia)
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
          rw [hind]; exact takeAlongBuf_ind_lt hp hi hb)) * B + b]'(by
        rw [← Storage.size_eq]
        have := takeAlongSame_bound hp (hw _ (by rw [hind]; exact takeAlongBuf_ind_lt hp hi hb)) hb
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

/-- The positions `ind` along `axis`, as the array API's `take_along_axis`: `ind` has as many axes as
`a`, and the two broadcast together along the other axes, to `r` (with length `1` along `axis`). The
entry of the result at `j` is the entry of `a` at `j`, broadcast, with its coordinate along `axis`
replaced by the entry of `ind` at `j`, broadcast. When `a` and `ind` have the same shape outside
`axis`, no broadcasting is needed and the result is computed slab by slab (`takeAlongSame`). -/
def takeAlongAxis (a : NDArray α) (ind : NDArray Int) (axis : Nat) (r : Shape)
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

/-- The row-major positions of the entries of `mask` that are `true`, in increasing order. -/
def maskPositions (mask : NDArray Bool) : Array Nat :=
  ufold mask.shape.size (fun i hi acc =>
    if mask.toArray[i]'(by rw [size_toArray]; exact hi) then acc.push i else acc)
    (Array.emptyWithCapacity mask.shape.size)

theorem fold_maskPositions (xs : Array Bool) : ∀ (n : Nat) (hn : n ≤ xs.size),
    (Nat.fold n (fun i hi acc => if xs[i]'(by lia) then acc.push i else acc) #[]).toList =
      ((xs.toList.take n).zipIdx.filter (·.1)).map (·.2)
  | 0, _ => by simp
  | n + 1, hn => by
    rw [Nat.fold_succ, List.take_add_one, List.zipIdx_append]
    have ih := fold_maskPositions xs n (by lia)
    have hl : (xs.toList.take n).length = n := by simp; lia
    have hx : xs.toList[n]? = some xs[n] := by simp [show n < xs.size by lia]
    rw [hx, Option.toList_some, List.zipIdx_singleton, hl, Nat.zero_add, List.filter_append,
      List.map_append, ← ih]
    split
    · rename_i hx
      simp [hx]
    · rename_i hx
      simp [hx]

theorem toList_maskPositions (mask : NDArray Bool) :
    (maskPositions mask).toList = ((mask.toList.zipIdx.filter (·.1)).map (·.2)) := by
  have := fold_maskPositions mask.toArray mask.shape.size (by simp)
  rw [List.take_of_length_le (by simp)] at this
  simp only [maskPositions, ufold_eq_fold, NDArray.toList, Array.emptyWithCapacity_eq]
  exact this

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
      exact gatherAxis_off_bound (hpos k hk)⟩

/-- Boolean-mask indexing `a[mask]`, for a mask with the shape of the leading axes of `a`: the
subarrays of `a` at the positions where `mask` is true, in row-major order, along a new first axis.
The entry at `k :: j` is the entry of `a` at the `k`-th multi-index of `nonzeroIndicesBy id mask`
followed by `j`. Each subarray is copied as a contiguous block. -/
def maskIndex (a : NDArray α) (mask : NDArray Bool) (h : a.shape.take mask.ndim = mask.shape) :
    NDArray α :=
  a.maskIndexBy mask h (maskPositions mask) (maskPositions_lt mask)
    (Shape.size (a.shape.drop mask.ndim)) rfl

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

/-- Boolean-mask indexing `a[mask]` as in NumPy. Panics where NumPy raises. -/
def maskIndex! (a : NDArray α) (mask : NDArray Bool) : NDArray α :=
  getOrPanic (a.maskIndex? mask) "boolean index does not match the array"

end NDArray

end Numeric
