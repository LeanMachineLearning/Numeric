/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.NDArray.Index.Defs
public import Numeric.NDArray.Index.Impl
public import Numeric.Properties.NDArray.Index.Impl
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Index.Impl

/-!
# Basic indexing

The array API's basic indexing: a list of integers, slices `start:stop:step`, at most one ellipsis
`...`, and `newaxis`. `NDArray.index? a items` resolves the index expression against the shape of `a`
(`resolveIndex`) and returns the selected entries.

* An integer selects one position along its axis and removes the axis. Negative integers count from
  the end. Out-of-range integers are errors.
* A slice selects positions `start, start + step, …` along its axis, with Python's rules for
  defaults, negative values and clamping (`Slice.normalize`).
* `...` stands for as many full slices as needed, and missing trailing items are full slices.
* `newaxis` inserts an axis of length `1`.

The resolved indices, `AxisSel`, are defined in `Numeric.NDArray.Index.Defs`. `resolveIndex_valid`
proves that a resolved index only selects positions inside the array, and `getElem_index` gives the
entries of the result. On a resolved index, `index` is a specification, the gather along
`AxisSel.source`; its code is `indexImpl`, an affine gather (`index_eq_indexImpl`). The code of the
specifications of this file is in `Numeric.NDArray.Index.Impl`.

## Assignment

NumPy's `a[idx] = v` changes `a` in place. Numeric arrays are values: `NDArray.setIndex? a items v`
returns the array `a` with the entries selected by `items` replaced by those of `v`, broadcast to the
shape of the selection, and `NDArray.fillIndex? a items x` replaces them by `x`. On a resolved index,
`setIndex` and `fillIndex` are specifications, scatters (`NDArray.scatter`); their code,
`setIndexImpl` and `fillIndexImpl`, writes the entries in place when the buffer of `a` is not shared
(`Storage.scatterRows`), so that a sequence of assignments to an array that is not used elsewhere
copies nothing. As in NumPy:

* `v` may have more axes than the selection, if the extra leading axes have length `1`
  (`stripOnes`);
* an index made of one integer per axis selects a single entry, and `v` must then be
  0-dimensional (NumPy refuses a one-entry array of higher dimension there).
-/

public section

universe u v

namespace Numeric

/-- A slice `start:stop:step`, as in Python. A missing component takes its default value. -/
structure Slice where
  start : Option Int := none
  stop : Option Int := none
  step : Option Int := none
deriving Repr, @[expose] DecidableEq, Inhabited

/-- An entry of a basic index: an integer, a slice, an ellipsis `...` or `newaxis`. -/
inductive IndexItem where
  | int (i : Int)
  | slice (s : Slice)
  | ellipsis
  | newaxis
deriving Repr, @[expose] DecidableEq, Inhabited

/-- Python's clamping of a slice bound to `[lower, upper]`, after adding `n` to negative values. -/
@[expose] def Slice.clampBound (n : Nat) (lower upper : Int) (b : Int) : Int :=
  max lower (min upper (if b < 0 then b + n else b))

/-- The first selected position, the step and the number of selected positions of the slice `sl`
along an axis of length `n`, following Python's `slice.indices`. Returns `none` for a zero step. -/
@[expose] def Slice.normalize (sl : Slice) (n : Nat) : Option (Int × Int × Nat) :=
  let step := sl.step.getD 1
  if step = 0 then none
  else if step < 0 then
    let start := match sl.start with
      | none => (n : Int) - 1
      | some b => clampBound n (-1) (n - 1) b
    let stop := match sl.stop with
      | none => -1
      | some b => clampBound n (-1) (n - 1) b
    some (start, step, (if stop < start then (start - stop - 1) / (-step) + 1 else 0).toNat)
  else
    let start := match sl.start with
      | none => 0
      | some b => clampBound n 0 n b
    let stop := match sl.stop with
      | none => (n : Int)
      | some b => clampBound n 0 n b
    some (start, step, (if start < stop then (stop - start - 1) / step + 1 else 0).toNat)

theorem Slice.clampBound_mem {n : Nat} {lower upper b : Int} (h : lower ≤ upper) :
    lower ≤ clampBound n lower upper b ∧ clampBound n lower upper b ≤ upper := by
  unfold clampBound
  lia

theorem Slice.bound_mem {n : Nat} {lower upper d : Int} (h : lower ≤ upper) (hd : lower ≤ d ∧ d ≤ upper)
    (b : Option Int) :
    lower ≤ (match b with | none => d | some b => clampBound n lower upper b) ∧
      (match b with | none => d | some b => clampBound n lower upper b) ≤ upper := by
  cases b with
  | none => exact hd
  | some b => exact clampBound_mem h

/-- Every position selected by a normalized slice lies inside the axis. -/
theorem Slice.normalize_mem {sl : Slice} {n : Nat} {start step : Int} {len : Nat}
    (h : sl.normalize n = some (start, step, len)) {k : Nat} (hk : k < len) :
    0 ≤ start + k * step ∧ start + k * step < n := by
  unfold normalize at h
  generalize hst : sl.step.getD 1 = st at h
  by_cases h0 : st = 0
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hneg : st < 0
    · simp only [hneg, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      have hs := Slice.bound_mem (n := n) (lower := -1) (upper := n - 1) (d := n - 1) (by lia)
        (by lia) sl.start
      have ht := Slice.bound_mem (n := n) (lower := -1) (upper := n - 1) (d := -1) (by lia)
        (by lia) sl.stop
      rw [h1] at hs
      rw [h1] at h3
      generalize (match sl.stop with
        | none => -1
        | some b => clampBound n (-1) (n - 1) b) = stop at ht h3
      subst h3
      rw [Int.lt_toNat] at hk
      split at hk
      · have hd : 0 < -st := by lia
        have hq : (k : Int) ≤ (start - stop - 1) / (-st) := by
          generalize (start - stop - 1) / (-st) = q at hk ⊢
          lia
        have hkd : (k : Int) * (-st) ≤ start - stop - 1 := (Int.le_ediv_iff_mul_le hd).1 hq
        have e : (k : Int) * st = -((k : Int) * (-st)) := by rw [Int.mul_neg, Int.neg_neg]
        rw [e]
        have : 0 ≤ (k : Int) * (-st) := Int.mul_nonneg (by lia) (by lia)
        generalize (k : Int) * (-st) = m at *
        lia
      · lia
    · simp only [hneg, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      have hs := Slice.bound_mem (n := n) (lower := 0) (upper := n) (d := 0) (by lia)
        (by lia) sl.start
      have ht := Slice.bound_mem (n := n) (lower := 0) (upper := n) (d := n) (by lia)
        (by lia) sl.stop
      rw [h1] at hs
      rw [h1] at h3
      generalize (match sl.stop with
        | none => (n : Int)
        | some b => clampBound n 0 n b) = stop at ht h3
      subst h3
      rw [Int.lt_toNat] at hk
      split at hk
      · have hd : 0 < st := by lia
        have hq : (k : Int) ≤ (stop - start - 1) / st := by
          generalize (stop - start - 1) / st = q at hk ⊢
          lia
        have hkd : (k : Int) * st ≤ stop - start - 1 := (Int.le_ediv_iff_mul_le hd).1 hq
        have : 0 ≤ (k : Int) * st := Int.mul_nonneg (by lia) (by lia)
        generalize (k : Int) * st = m at *
        lia
      · lia

/-! ### Resolution -/

/-- An integer index along an axis of length `n`, possibly negative and then counted from the end,
as a position in `0, …, n - 1`. -/
@[expose] def normalizeIndex (n : Nat) (i : Int) : Option Nat :=
  if 0 ≤ i ∧ i < n then some i.toNat
  else if i < 0 ∧ 0 ≤ i + n then some (i + n).toNat
  else none

theorem normalizeIndex_lt {n : Nat} {i : Int} {k : Nat} (h : normalizeIndex n i = some k) : k < n := by
  unfold normalizeIndex at h
  split at h
  · cases h; lia
  · split at h
    · cases h; lia
    · cases h

/-- The full slices of the axes `s`: the resolution of the items missing at the end of an index. -/
@[expose] def AxisSel.fullSlices : Shape → List AxisSel
  | [] => []
  | n :: s => .range 0 1 n :: fullSlices s

theorem AxisSel.valid_fullSlices : (s : Shape) → Valid (fullSlices s) s
  | [] => trivial
  | n :: s => ⟨fun k hk => by simp; lia, valid_fullSlices s⟩

/-- Resolves the items of a basic index, without ellipsis, against the input axes `s`. It recurses on
the items only (missing trailing items are `AxisSel.fullSlices`), so that the kernel evaluates it. -/
@[expose] def resolveItems : List IndexItem → Shape → Except String (List AxisSel)
  | [], [] => .ok []
  -- Missing trailing items are full slices.
  | [], n :: s => .ok (.range 0 1 n :: AxisSel.fullSlices s)
  | .int i :: items, n :: s =>
    match normalizeIndex n i with
    | some k => (resolveItems items s).map (.index k :: ·)
    | none => .error s!"index {i} is out of bounds for an axis of length {n}"
  | .slice sl :: items, n :: s =>
    match sl.normalize n with
    | none => .error "slice step cannot be zero"
    | some (start, step, len) => (resolveItems items s).map (.range start step len :: ·)
  | .newaxis :: items, s => (resolveItems items s).map (.newaxis :: ·)
  | .ellipsis :: _, _ => .error "an ellipsis must be expanded before resolution"
  | _ :: _, [] => .error "too many indices for the array"

/-- Replaces the ellipsis, if any, by as many full slices as needed for `ndim` axes. -/
@[expose] def expandEllipsis (items : List IndexItem) (ndim : Nat) : Except String (List IndexItem) :=
  let consumed := items.countP fun | .int _ | .slice _ => true | _ => false
  match items.count .ellipsis with
  | 0 => .ok items
  | 1 =>
    if consumed ≤ ndim then
      .ok (items.flatMap fun
        | .ellipsis => List.replicate (ndim - consumed) (.slice {})
        | it => [it])
    else .error "too many indices for the array"
  | _ => .error "an index can only have a single ellipsis"

/-- Resolves a basic index against the shape `s`. -/
@[expose] def resolveIndex (items : List IndexItem) (s : Shape) : Except String (List AxisSel) := do
  let items ← expandEllipsis items s.length
  resolveItems items s

theorem resolveItems_valid {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveItems items s = .ok ops) : AxisSel.Valid ops s := by
  induction items generalizing s ops with
  | nil =>
    cases s with
    | nil => simp [resolveItems] at h; cases h; trivial
    | cons n s =>
      simp only [resolveItems, Except.ok.injEq] at h
      subst h
      exact AxisSel.valid_fullSlices (n :: s)
  | cons it items ih =>
    cases it with
    | newaxis =>
      simp only [resolveItems] at h
      cases hr : resolveItems items s with
      | error e => simp [hr, Except.map] at h
      | ok rest =>
        simp only [hr, Except.map, Except.ok.injEq] at h
        subst h
        have := ih hr
        cases s <;> exact this
    | ellipsis => cases s <;> simp [resolveItems] at h
    | int i =>
      cases s with
      | nil => simp [resolveItems] at h
      | cons n s =>
        simp only [resolveItems] at h
        split at h
        · rename_i k hk
          cases hr : resolveItems items s with
          | error e => simp [hr, Except.map] at h
          | ok rest =>
            simp only [hr, Except.map, Except.ok.injEq] at h
            subst h
            exact ⟨normalizeIndex_lt hk, ih hr⟩
        · cases h
    | slice sl =>
      cases s with
      | nil => simp [resolveItems] at h
      | cons n s =>
        simp only [resolveItems] at h
        split at h
        · cases h
        · rename_i start step len hsl
          cases hr : resolveItems items s with
          | error e => simp [hr, Except.map] at h
          | ok rest =>
            simp only [hr, Except.map, Except.ok.injEq] at h
            subst h
            exact ⟨fun k hk => Slice.normalize_mem hsl hk, ih hr⟩

/-- A resolved index selects positions inside the array. -/
theorem resolveIndex_valid {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveIndex items s = .ok ops) : AxisSel.Valid ops s := by
  simp only [resolveIndex, bind, Except.bind] at h
  split at h
  · cases h
  · exact resolveItems_valid h

/-- Whether `items` is NumPy's full integer index of an array with `ndim` axes: one integer per axis,
and nothing else. NumPy then assigns a single entry, from a 0-dimensional value only. -/
@[expose] def isFullIntIndex (items : List IndexItem) (ndim : Nat) : Bool :=
  items.length == ndim && items.all fun | .int _ => true | _ => false

/-- The shape `s` of a value assigned to a selection with `n` axes, without its extra leading axes of
length `1`: NumPy strips them before broadcasting. -/
@[expose] def stripOnes : Shape → Nat → Shape
  | [], _ => []
  | d :: s, n => if d = 1 ∧ n < s.length + 1 then stripOnes s n else d :: s

theorem size_stripOnes : (s : Shape) → (n : Nat) → Shape.size (stripOnes s n) = Shape.size s
  | [], _ => rfl
  | d :: s, n => by
    unfold stripOnes
    split
    · rename_i hd
      rw [size_stripOnes s n, Shape.size_cons, hd.1, Nat.one_mul]
    · rfl

/-! ### Indexing -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- The entries of `a` selected by the resolved index `ops`: the entry at `j` is the entry of `a` at
`AxisSel.source ops j`. This is the specification; the code is `indexImpl` (`index_eq_indexImpl`). -/
@[expose] noncomputable def index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    NDArray α :=
  a.gather (AxisSel.outShape ops) (AxisSel.source ops) fun _ hj => AxisSel.inBounds_source h hj

/-- A resolved index that selects every entry in place selects `a`. -/
theorem index_of_isIdentity (a : NDArray α) {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (hi : AxisSel.isIdentity ops a.shape = true) : a.index ops h = a := by
  apply NDArray.ext (by simp only [index, gather, shape_ofFn]; exact AxisSel.outShape_of_isIdentity hi)
  intro j hj _
  simp only [index, gather, getElem_ofFn]
  refine getElem_congr (AxisSel.source_of_isIdentity hi ?_) _
  rw [hj.length_eq]
  simp only [index, gather, shape_ofFn, AxisSel.outShape_of_isIdentity hi]

/-- The selection of a resolved index is that of the index without its new axes, reshaped. -/
theorem index_eq_reshape_dropNew (a : NDArray α) {ops : List AxisSel}
    (h : AxisSel.Valid ops a.shape) :
    a.index ops h = (a.index (AxisSel.dropNew ops) (AxisSel.valid_dropNew h)).reshape
      (AxisSel.outShape ops)
      (by simp only [index, gather, shape_ofFn, AxisSel.size_outShape_dropNew]) := by
  apply NDArray.ext (by simp only [index, gather, shape_ofFn, shape_reshape])
  intro j hj hj'
  have hjo : InBounds j (AxisSel.outShape ops) := hj
  rw [getElem_reshape]
  unfold index
  simp only [getElem_gather]
  refine (getElem_gather ..).trans (getElem_congr ?_ _)
  have e : Shape.unflattenIndex (AxisSel.outShape (AxisSel.dropNew ops))
      (Shape.flatIndex (AxisSel.outShape ops) j) = AxisSel.dropNewIdx ops j := by
    rw [← AxisSel.flatIndex_dropNewIdx hjo,
      Shape.unflattenIndex_flatIndex (AxisSel.inBounds_dropNewIdx hjo)]
  simp only [shape_gather, e, AxisSel.source_dropNewIdx hjo]

/-- `index` of a resolved index is its affine gather, or the array itself. -/
theorem index_eq_indexGather (a : NDArray α) {ops : List AxisSel} (h : AxisSel.Valid ops a.shape) :
    a.index ops h = a.indexGather ops h := by
  unfold indexGather
  split
  · rename_i hi
    exact index_of_isIdentity a h hi
  apply NDArray.ext (by simp only [index, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro j _ _
  simp only [index, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

/-- The code of `index` computes `index`. -/
@[csimp] theorem index_eq_indexImpl : @index = @indexImpl := by
  funext α _ a ops h
  rw [index_eq_reshape_dropNew]
  unfold indexImpl
  congr 1
  exact index_eq_indexGather ..

/-- Basic indexing, as in the array API: the entries of `a` selected by `items`, or an error
message. -/
@[expose] def index? (a : NDArray α) (items : List IndexItem) : Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .ok ops => .ok (a.index ops (resolveIndex_valid h))
  | .error e => .error e

/-- Basic indexing, as in the array API. Panics on an invalid index. -/
def index! (a : NDArray α) (items : List IndexItem) : NDArray α :=
  match a.index? items with
  | .ok b => b
  | .error e => panic! e

/-! ### Assignment -/

section Scatter

open Shape

/-- The array `a` with the entry `f j` written at the multi-index `g j`, for the multi-indices `j` of
`t` in row-major order: where several `j` have the same `g j`, the last write stays. This is the
counterpart of `gather` for writes, which the specifications of assignments use. -/
@[expose] noncomputable def scatter (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α) :
    NDArray α :=
  let xs : Vector α a.shape.size := Fin.foldl t.size (fun xs k =>
    xs.set (flatIndex a.shape (g (unflattenIndex t k))) (f _ (inBounds_unflattenIndex k.2))
      (flatIndex_lt (hg _ (inBounds_unflattenIndex k.2)))) ⟨a.toArray, a.size_toArray⟩
  ofArray a.shape xs.toArray xs.size_toArray

@[simp] theorem shape_scatter (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α) :
    (a.scatter t g hg f).shape = a.shape := by
  rfl

/-- `scatter` writes the entries `f j` at the positions of the `g j` in the entries of `a`, in the
row-major order of `t`. -/
theorem toArray_scatter (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (f : (j : List Nat) → InBounds j t → α) :
    (a.scatter t g hg f).toArray =
      Nat.fold t.size (fun k hk acc => acc.setIfInBounds (flatIndex a.shape (g (unflattenIndex t k)))
        (f _ (inBounds_unflattenIndex hk))) a.toArray := by
  simp only [scatter, toArray_ofArray, Fin.foldl_eq_finRange_foldl, Nat.fold_eq_finRange_foldl]
  exact Vector.toArray_foldl_set (fun k : Fin t.size => flatIndex a.shape (g (unflattenIndex t k)))
    (fun k => flatIndex_lt (hg _ (inBounds_unflattenIndex k.2)))
    (fun k => f _ (inBounds_unflattenIndex k.2)) _ _

/-- NumPy's `a[idx] = v` for the resolved basic index `ops`: the entries of `a` selected by `ops` are
replaced by the entries of `v` broadcast to the shape of the selection, in the row-major order of
the selection. This is the specification; the code is `setIndexImpl` (`setIndex_eq_setIndexImpl`). -/
@[expose] noncomputable def setIndex (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    NDArray α :=
  a.scatter (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
    fun j hj => v[broadcastIndex v.shape j]'(inBounds_broadcastIndex hv hj)

/-- `setIndex` writes the entries of `v`, broadcast to the selection, at the selected positions of
`a`, in the row-major order of the selection. -/
theorem toArray_setIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndex ops h v hv).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          (v.toArray[flatIndex v.shape (broadcastIndex v.shape (unflattenIndex (AxisSel.outShape ops) k))]'(by
            rw [size_toArray]
            exact flatIndex_lt (inBounds_broadcastIndex hv (inBounds_unflattenIndex hk)))))
        a.toArray := by
  simp only [setIndex, toArray_scatter, getElem_eq_toArray]

/-- The code of `setIndex` computes `setIndex`. -/
@[csimp] theorem setIndex_eq_setIndexImpl : @setIndex = @setIndexImpl := by
  funext α _ a ops h v hv
  exact ext_iff'.2 ⟨by rw [shape_setIndexImpl]; rfl,
    (toArray_setIndex a ops h v hv).trans (toArray_setIndexImpl a ops h v hv).symm⟩

/-- NumPy's `a[idx] = x` for the resolved basic index `ops` and a scalar `x`: the entries of `a`
selected by `ops` are replaced by `x`. This is the specification; the code is `fillIndexImpl`
(`fillIndex_eq_fillIndexImpl`). -/
@[expose] noncomputable def fillIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) : NDArray α :=
  a.scatter (AxisSel.outShape ops) (AxisSel.source ops) (fun _ hj => AxisSel.inBounds_source h hj)
    fun _ _ => x

/-- `fillIndex` writes `x` at the selected positions of `a`. -/
theorem toArray_fillIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) :
    (a.fillIndex ops h x).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k _ acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          x) a.toArray := by
  simp only [fillIndex, toArray_scatter]

/-- The code of `fillIndex` computes `fillIndex`. -/
@[csimp] theorem fillIndex_eq_fillIndexImpl : @fillIndex = @fillIndexImpl := by
  funext α _ a ops h x
  exact ext_iff'.2 ⟨by rw [shape_fillIndexImpl]; rfl,
    (toArray_fillIndex a ops h x).trans (toArray_fillIndexImpl a ops h x).symm⟩

end Scatter

/-- NumPy's `a[items] = v` for a basic index: the array `a` with the entries selected by `items`
replaced by those of `v`, broadcast to the shape of the selection after removing its extra leading
axes of length `1` (`stripOnes`). Returns an error where NumPy raises: an invalid index, a value that
does not broadcast to the selection, or a value with axes for a full integer index (one integer per
axis), which selects a single entry.

Departure from NumPy: for a full integer index NumPy converts the value to a Python scalar, and
Python's `bool` accepts an array with a single entry of any shape, so a boolean array also accepts
`a[0, 0] = [True]`. Numeric requires a 0-dimensional value for every element type, as NumPy does for
the other data types. -/
@[expose] def setIndex? (a : NDArray α) (items : List IndexItem) (v : NDArray α) :
    Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .error e => .error e
  | .ok ops =>
    if isFullIntIndex items a.ndim && v.ndim != 0 then
      .error "setting an array element with a sequence"
    else if hv : BroadcastsTo (stripOnes v.shape (AxisSel.outShape ops).length)
        (AxisSel.outShape ops) then
      .ok (a.setIndex ops (resolveIndex_valid h)
        (v.reshape (stripOnes v.shape (AxisSel.outShape ops).length) (size_stripOnes _ _)) hv)
    else
      .error s!"could not broadcast input array from shape {v.shape} into shape {AxisSel.outShape ops}"

/-- NumPy's `a[items] = v` for a basic index. Panics where NumPy raises. -/
def setIndex! (a : NDArray α) (items : List IndexItem) (v : NDArray α) : NDArray α :=
  match a.setIndex? items v with
  | .ok b => b
  | .error e => panic! e

/-- NumPy's `a[items] = x` for a basic index and a scalar `x`: the array `a` with the entries selected
by `items` replaced by `x`. Returns an error for an invalid index. -/
@[expose] def fillIndex? (a : NDArray α) (items : List IndexItem) (x : α) :
    Except String (NDArray α) :=
  match h : resolveIndex items a.shape with
  | .error e => .error e
  | .ok ops => .ok (a.fillIndex ops (resolveIndex_valid h) x)

/-- NumPy's `a[items] = x` for a basic index and a scalar `x`. Panics on an invalid index. -/
def fillIndex! (a : NDArray α) (items : List IndexItem) (x : α) : NDArray α :=
  match a.fillIndex? items x with
  | .ok b => b
  | .error e => panic! e

end NDArray

end Numeric
