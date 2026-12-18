/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.NDArray.Sort
public import Numeric.Properties.NDArray.Reduce
public import Numeric.Properties.NDArray.Sort
public import Numeric.Properties.NDArray.Fiber
public import Numeric.NDArray.Quantile.Impl
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort
import all Numeric.NDArray.Quantile.Impl

/-!
# `median`, `quantile` and `percentile`

NumPy's order statistics along axes, with its default method (`linear`). Each fiber is sorted in
NumPy's order (`SortOrder.le`: NaNs last), then:

* `medianSorted` is NumPy's `median`: the middle entry, or the mean of the two middle entries, as
  NumPy's `mean` computes it (`MedianOps.mean2`); NaN for an empty fiber; the NaN itself if the fiber
  contains one.
* `quantileSorted` is NumPy's `quantile` at `q ∈ [0, 1]`: the virtual index `v = (n - 1) * q` in
  `float64`, and the interpolation `QuantileOps.lerp` (NumPy's `_lerp`) between the entries at
  `⌊v⌋` and `⌊v⌋ + 1` with weight `v - ⌊v⌋`. For `v ≥ n - 1` NumPy takes the last entry twice with the
  weight `v + 1` (its index `-1`), which this reproduces, together with the consequences: the
  quantile `1` of a fiber whose maximum is infinite is NaN, as in NumPy.

The results are in `float64` for integer and boolean entries, and in the type of the entries for
floats. On integers, `lerp` computes the difference of the two entries in their type, which wraps
around as in NumPy (whose `quantile` of the `int8` entries `-100` and `100` at `0.5` is `128.0`).
NumPy's `quantile` rejects booleans; its `median` accepts them.

Departure: NumPy selects the entries with `partition`, which is not stable; when a fiber holds both
`0.0` and `-0.0`, the zero it picks, and so the sign of a zero result, depends on its algorithm.
Numeric sorts stably.

These operations are compositions of `reduceSorted`, the reduction by a function of the fibers
sorted in NumPy's order, exposed so that the kernel evaluates them where their arithmetic reduces.
`reduceSorted` is a specification, `reduce` of the sorted fibers as lists; it takes, besides the
function `F` of the sorted list, a function `G` that computes the same from the entries read in
place (`medianSortedAt`, `quantileSortedAt`, …). Its code `reduceSortedImpl`
(`Numeric.NDArray.Quantile.Impl`) sorts all the fibers along consecutive axes in one pass and applies
`G` to each sorted lane where it lies in the buffer.
-/

public section

universe u

namespace Numeric

open Shape

/-- The arithmetic of NumPy's `median` on entries of type `α`, with results of type `β`. -/
class MedianOps (α : Type) (β : outParam Type) where
  /-- The mean of one entry, as NumPy's `mean` computes it (`0 + x`, then the division by `1`). -/
  mean1 : α → β
  /-- The mean of two entries, as NumPy's `mean` computes it (`(0 + x) + y`, divided by `2`). -/
  mean2 : α → α → β
  /-- An entry as a result, unchanged (a NaN). -/
  ofEntry : α → β
  /-- NaN, the median of no entries. -/
  nan : β
  /-- Whether an entry is NaN. -/
  isNaN : α → Bool

/-- The arithmetic of NumPy's `quantile`: `lerp a b t` is NumPy's `_lerp(a, b, t)` for the `float64`
weight `t`: `a + (b - a) * t`, or `b - (b - a) * (1 - t)` if `t ≥ 0.5`. -/
class QuantileOps (α : Type) (β : outParam Type) extends MedianOps α β where
  lerp : α → α → Float → β

/-- The mean and interpolation of integers, in `float64`: the difference is computed in `α`, where
it wraps around as in NumPy. -/
@[expose, reducible] def QuantileOps.ofInt (α : Type) [Sub α] [AsType α Float] : QuantileOps α Float where
  mean1 x := (0 + AsType.cast x) / 1
  mean2 x y := ((0 + AsType.cast x) + AsType.cast y) / 2
  ofEntry x := AsType.cast x
  nan := 0 / 0
  isNaN _ := false
  lerp a b t :=
    let d : Float := AsType.cast (b - a)
    if t ≥ 0.5 then AsType.cast b - d * (1 - t) else AsType.cast a + d * t

instance : QuantileOps Int8 Float := .ofInt Int8
instance : QuantileOps Int16 Float := .ofInt Int16
instance : QuantileOps Int32 Float := .ofInt Int32
instance : QuantileOps Int64 Float := .ofInt Int64
instance : QuantileOps UInt8 Float := .ofInt UInt8
instance : QuantileOps UInt16 Float := .ofInt UInt16
instance : QuantileOps UInt32 Float := .ofInt UInt32
instance : QuantileOps UInt64 Float := .ofInt UInt64

instance : QuantileOps Float Float where
  mean1 x := (0 + x) / 1
  mean2 x y := ((0 + x) + y) / 2
  ofEntry x := x
  nan := 0 / 0
  isNaN := Float.isNaN
  lerp a b t :=
    let d := b - a
    if t ≥ 0.5 then b - d * (1 - t) else a + d * t

/-- On `float32`, the weights are rounded to `float32`, as NumPy converts a Python float in an
operation with a `float32` array. -/
instance : QuantileOps Float32 Float32 where
  mean1 x := (0 + x) / 1
  mean2 x y := ((0 + x) + y) / 2
  ofEntry x := x
  nan := 0 / 0
  isNaN := Float32.isNaN
  lerp a b t :=
    let d := b - a
    if t ≥ 0.5 then b - d * (1 - t).toFloat32 else a + d * t.toFloat32

/-- Booleans have a median (NumPy's `mean` of booleans, in `float64`) but no quantile. -/
instance : MedianOps Bool Float where
  mean1 x := (0 + AsType.cast x) / 1
  mean2 x y := ((0 + AsType.cast x) + AsType.cast y) / 2
  ofEntry x := AsType.cast x
  nan := 0 / 0
  isNaN _ := false

variable {α β : Type}

/-- NumPy's `median` of the sorted entries `xs` (NaNs last). -/
@[expose] def medianSorted [MedianOps α β] (xs : List α) : β :=
  match xs.getLast? with
  | none => MedianOps.nan α
  | some last =>
    if MedianOps.isNaN last then MedianOps.ofEntry last
    else
      let n := xs.length
      if n % 2 = 1 then MedianOps.mean1 (xs.getD (n / 2) last)
      else MedianOps.mean2 (xs.getD (n / 2 - 1) last) (xs.getD (n / 2) last)

/-- NumPy's `quantile` at `q` of the sorted entries `xs` (NaNs last), with the `linear` method.
Meaningful for `xs ≠ []` (NumPy raises otherwise). -/
@[expose] def quantileSorted [QuantileOps α β] (xs : List α) (q : Float) : β :=
  match xs.getLast? with
  | none => MedianOps.nan α
  | some last =>
    if MedianOps.isNaN last then MedianOps.ofEntry last
    else
      let top := Float.ofNat (xs.length - 1)
      let v := top * q
      if v ≥ top then QuantileOps.lerp last last (v + 1)
      else
        let p := v.floor
        let i := p.toUInt64.toNat
        QuantileOps.lerp (xs.getD i last) (xs.getD (i + 1) last) (v - p)

/-- NumPy's `median` of the sorted entries `xs` through masked arrays (`numpy.ma.median`, which
`nanmedian` uses along an axis shorter than `600` of an array that keeps an axis): the sum of the
two middle entries divided by `2`, where the middle entry counts twice when there is an odd number
of entries (so that `[1e308]` has the median `inf`). NaN for no entries. -/
@[expose] def medianPairSorted [MedianOps α β] (xs : List α) : β :=
  match xs.getLast? with
  | none => MedianOps.nan α
  | some last =>
    let n := xs.length
    if n % 2 = 1 then MedianOps.mean2 (xs.getD (n / 2) last) (xs.getD (n / 2) last)
    else MedianOps.mean2 (xs.getD (n / 2 - 1) last) (xs.getD (n / 2) last)

/-- Whether `q` is a valid quantile: `0 ≤ q ≤ 1` (not NaN). -/
@[expose] def validQuantile (q : Float) : Bool := 0 ≤ q && q ≤ 1

/-- `medianSorted` of the entries `get 0, …, get (n - 1)`, read where they lie
(`medianSortedAt_eq`). -/
@[expose] def medianSortedAt [MedianOps α β] (n : Nat) (get : (k : Nat) → k < n → α) : β :=
  if h : n = 0 then MedianOps.nan α
  else
    let last := get (n - 1) (by lia)
    if MedianOps.isNaN last then MedianOps.ofEntry last
    else if n % 2 = 1 then MedianOps.mean1 (get (n / 2) (by lia))
    else MedianOps.mean2 (get (n / 2 - 1) (by lia)) (get (n / 2) (by lia))

theorem getLast?_eq_getElem' {xs : List α} (h : xs.length ≠ 0) :
    xs.getLast? = some (xs[xs.length - 1]'(by lia)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]

theorem getD_of_lt {xs : List α} {i : Nat} (h : i < xs.length) (d : α) : xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem dite_getD (xs : List α) (i : Nat) (d : α) :
    (if hi : i < xs.length then xs[i] else d) = xs.getD i d := by
  split
  · rename_i hi; rw [getD_of_lt hi]
  · rename_i hi; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)]; rfl

theorem medianSortedAt_eq [MedianOps α β] (xs : List α) :
    medianSortedAt (β := β) xs.length (fun k hk => xs[k]) = medianSorted xs := by
  unfold medianSortedAt medianSorted
  by_cases h : xs.length = 0
  · rw [List.length_eq_zero_iff.1 h]; rfl
  · simp only [h, ↓reduceDIte, getLast?_eq_getElem' h]
    rw [getD_of_lt (show xs.length / 2 < xs.length by lia),
      getD_of_lt (show xs.length / 2 - 1 < xs.length by lia)]

/-- `quantileSorted` of the entries `get 0, …, get (n - 1)`, read where they lie
(`quantileSortedAt_eq`). -/
@[expose] def quantileSortedAt [QuantileOps α β] (q : Float) (n : Nat) (get : (k : Nat) → k < n → α) :
    β :=
  if h : n = 0 then MedianOps.nan α
  else
    let last := get (n - 1) (by lia)
    if MedianOps.isNaN last then MedianOps.ofEntry last
    else
      let top := Float.ofNat (n - 1)
      let v := top * q
      if v ≥ top then QuantileOps.lerp last last (v + 1)
      else
        let p := v.floor
        let i := p.toUInt64.toNat
        QuantileOps.lerp (if hi : i < n then get i hi else last)
          (if hi : i + 1 < n then get (i + 1) hi else last) (v - p)

theorem quantileSortedAt_eq [QuantileOps α β] (q : Float) (xs : List α) :
    quantileSortedAt (β := β) q xs.length (fun k hk => xs[k]) = quantileSorted xs q := by
  unfold quantileSortedAt quantileSorted
  by_cases h : xs.length = 0
  · rw [List.length_eq_zero_iff.1 h]; rfl
  · simp only [h, ↓reduceDIte, getLast?_eq_getElem' h]
    rw [dite_getD, dite_getD]

/-- `medianPairSorted` of the entries `get 0, …, get (n - 1)`, read where they lie
(`medianPairSortedAt_eq`). -/
@[expose] def medianPairSortedAt [MedianOps α β] (n : Nat) (get : (k : Nat) → k < n → α) : β :=
  if h : n = 0 then MedianOps.nan α
  else if n % 2 = 1 then MedianOps.mean2 (get (n / 2) (by lia)) (get (n / 2) (by lia))
  else MedianOps.mean2 (get (n / 2 - 1) (by lia)) (get (n / 2) (by lia))

theorem medianPairSortedAt_eq [MedianOps α β] (xs : List α) :
    medianPairSortedAt (β := β) xs.length (fun k hk => xs[k]) = medianPairSorted xs := by
  unfold medianPairSortedAt medianPairSorted
  by_cases h : xs.length = 0
  · rw [List.length_eq_zero_iff.1 h]; rfl
  · simp only [h, ↓reduceDIte, getLast?_eq_getElem' h]
    rw [getD_of_lt (show xs.length / 2 < xs.length by lia),
      getD_of_lt (show xs.length / 2 - 1 < xs.length by lia)]

/-- `G` of the entries `get 0, …, get (n - 1)` that are not NaN: the entries are filtered into an
array. -/
@[expose, inline] def nonNaNAt [MedianOps α β] (G : (n : Nat) → ((k : Nat) → k < n → α) → β) (n : Nat)
    (get : (k : Nat) → k < n → α) : β :=
  let xs := (Array.ofFn fun k : Fin n => get k k.2).filter fun x => !MedianOps.isNaN (β := β) x
  G xs.size fun k hk => xs[k]

theorem nonNaNAt_eq [MedianOps α β] (G : (n : Nat) → ((k : Nat) → k < n → α) → β) (F : List α → β)
    (hG : ∀ xs : List α, G xs.length (fun k hk => xs[k]) = F xs) (xs : List α) :
    nonNaNAt G xs.length (fun k hk => xs[k]) =
      F (xs.filter fun x => !MedianOps.isNaN (β := β) x) := by
  rw [← hG]
  unfold nonNaNAt
  have e : (Array.ofFn fun k : Fin xs.length => xs[k]).filter
      (fun x => !MedianOps.isNaN (β := β) x) = (xs.filter fun x => !MedianOps.isNaN (β := β) x).toArray := by
    apply Array.toList_inj.1
    rw [Array.toList_filter, Array.toList_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h1 h2 => by simp
  have key : ∀ (arr : Array α) (l : List α), arr = l.toArray →
      G arr.size (fun k hk => arr[k]) = G l.length (fun k hk => l[k]) := by
    intro arr l h; subst h; rfl
  exact key _ _ e

namespace NDArray

variable [Storage α] [SortOrder α]

/-- The entries of `a` sorted in NumPy's order, as a list (`sortedList_eq`). -/
@[expose] def sortedList (a : NDArray α) : List α :=
  (a.flatten.sortBy SortOrder.le 0 (by simp [flatten, reshape, ndim])).toList

omit [SortOrder α] in
/-- The only lane of a 1-dimensional array is its list of entries. -/
theorem lane_zero_of_shape {b : NDArray α} {n : Nat} (hb : b.shape = [n]) : b.lane 0 [] = b.toList := by
  have hi : InBounds [] (b.shape.eraseIdx 0) := by rw [hb]; trivial
  rw [lane_eq_ofFn b 0 hi]
  apply List.ext_getElem (by simp [hb, toList])
  intro k h1 h2
  simp only [List.getElem_ofFn, List.insertIdx_zero, toList, Array.getElem_toList]
  rw [getElem_eq_toArray]
  congr 1
  simp [hb, flatIndex]

/-- `sortedList` is the merge sort of the entries in NumPy's order. -/
theorem sortedList_eq (a : NDArray α) : a.sortedList = a.toList.mergeSort SortOrder.le := by
  have hf : a.flatten.shape = [a.shape.size] := by simp [flatten]
  have h0 : 0 < a.flatten.ndim := by simp [hf, ndim]
  have hs : (a.flatten.sortBy SortOrder.le 0 h0).shape = [a.shape.size] := by
    rw [shape_sortBy, hf]
  unfold sortedList
  rw [← lane_zero_of_shape hs, lane_sortBy _ _ _ _ (by rw [hf]; trivial), lane_zero_of_shape hf]
  simp [toList]

/-- Reduces the axes of `a` where the mask `m` is `true` with `F` of each fiber sorted in NumPy's
order. `G` computes `F` from the entries read where they lie (`hG`); it is used by the code
`reduceSortedImpl` (`reduceSorted_eq_reduceSortedImpl`), which sorts the fibers along consecutive axes
in one pass. -/
@[expose] noncomputable def reduceSorted {β : Type} [Storage β] (F : List α → β)
    (G : (n : Nat) → ((k : Nat) → k < n → α) → β)
    (_hG : ∀ xs : List α, G xs.length (fun k hk => xs[k]) = F xs) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  a.reduce (fun f => F f.sortedList) m hm keepdims

omit [Storage α] [SortOrder α] in
/-- `G` of a list `xs` of length `n`, from a function equal to its entries, is `F xs`. -/
theorem G_eq_of_getElem {β : Type} {F : List α → β} {G : (n : Nat) → ((k : Nat) → k < n → α) → β}
    (hG : ∀ xs : List α, G xs.length (fun k hk => xs[k]) = F xs) (xs : List α) (n : Nat)
    (hn : xs.length = n) (g : (k : Nat) → k < n → α) (hg : ∀ k (hk : k < n), g k hk = xs[k]'(by lia)) :
    G n g = F xs := by
  subst hn
  rw [← hG]
  congr
  funext k hk
  exact hg k hk

omit [SortOrder α] in
theorem lanePos_lt_size_block (a : NDArray α) {m : List Bool} (hm : m.length = a.ndim) {p c : Nat}
    (hb : m = blockMask p c (m.length - p - c)) {j : List Nat} (hj : InBounds j (keptShape m a.shape))
    {k : Nat} (hk : k < blockMid a.shape p c) :
    Storage.lanePos (blockMid a.shape p c) (blockInner a.shape p c)
      (flatIndex (a.shape.take p) (j.take p)) (flatIndex (a.shape.drop (p + c)) (j.drop p)) k <
      a.toArray.size := by
  have hl' := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hj' := hj
  rw [hb, keptShape_blockMask (by lia)] at hj'
  have h12 := inBounds_take_drop (p := p) (by rw [List.length_take]; lia) hj'
  rw [size_toArray, size_eq_block a.shape p c]
  exact Storage.lanePos_lt (flatIndex_lt h12.1) (flatIndex_lt h12.2) hk

omit [SortOrder α] in
/-- A fiber along a block of axes is a lane of the buffer of `a`. -/
theorem getElem_toList_fiber_block (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) (k : Nat) (hk : k < (a.fiber m hm j hj).toList.length)
    (hk' : k < blockMid a.shape p c) :
    (a.fiber m hm j hj).toList[k] = a.toArray[Storage.lanePos (blockMid a.shape p c)
      (blockInner a.shape p c) (flatIndex (a.shape.take p) (j.take p))
      (flatIndex (a.shape.drop (p + c)) (j.drop p)) k]'(lanePos_lt_size_block a hm hb hj hk') := by
  have := getElem_toArray_fiber_block a m hm hb j hj k (by simpa [toList] using hk)
  simp only [toList, Array.getElem_toList]
  rw [this]
  rfl

omit [Storage α] [SortOrder α] in
/-- The entries of a lane whose positions are all in the buffer. -/
theorem getElem?_laneA {xs : Array α} {L inner q r : Nat}
    (h : ∀ k, k < L → Storage.lanePos L inner q r k < xs.size) {k : Nat} (hk : k < L) :
    (Storage.laneA xs L inner q r)[k]? = xs[Storage.lanePos L inner q r k]? := by
  unfold Storage.laneA
  rw [List.filterMap_range_eq_ofFn _ (fun k : Fin L => xs[Storage.lanePos L inner q r k]'(h k k.2))
    (fun k => Array.getElem?_eq_getElem _), List.getElem?_ofFn]
  simp [hk, Array.getElem?_eq_getElem (h k hk)]

omit [Storage α] [SortOrder α] in
theorem length_laneA {xs : Array α} {L inner q r : Nat}
    (h : ∀ k, k < L → Storage.lanePos L inner q r k < xs.size) :
    (Storage.laneA xs L inner q r).length = L := by
  unfold Storage.laneA
  rw [List.filterMap_range_eq_ofFn _ (fun k : Fin L => xs[Storage.lanePos L inner q r k]'(h k k.2))
    (fun k => Array.getElem?_eq_getElem _), List.length_ofFn]

/-- The fibers along a block of axes of `reduceSorted`, sorted in one pass: the entry at `j` of the
reduction is `G` of the sorted lane of the buffer of `a` through `j`. -/
theorem reduceSorted_block {β : Type} (F : List α → β) (G : (n : Nat) → ((k : Nat) → k < n → α) → β)
    (hG : ∀ xs : List α, G xs.length (fun k hk => xs[k]) = F xs) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) {p c : Nat} (hb : m = blockMask p c (m.length - p - c))
    (j : List Nat) (hj : InBounds j (reduceShape m a.shape keepdims))
    (hs : Storage.size a.buf = blockOuter a.shape p * blockMid a.shape p c * blockInner a.shape p c)
    (g : (k : Nat) → k < blockMid a.shape p c → α)
    (hg : ∀ k hk, (Storage.toArray (Storage.sortLanes SortOrder.le true _ _ _ a.buf hs))[
      Storage.lanePos (blockMid a.shape p c) (blockInner a.shape p c)
        (flatIndex (reduceShape m a.shape keepdims) j / blockInner a.shape p c)
        (flatIndex (reduceShape m a.shape keepdims) j % blockInner a.shape p c) k]? = some (g k hk)) :
    G (blockMid a.shape p c) g = F (a.fiber m hm (reduceKept m keepdims j)
      (inBounds_reduceKept hj)).sortedList := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [hdiv, hmod] at hg
  have hk := inBounds_reduceKept hj
  have hkept : keptShape m a.shape = a.shape.take p ++ a.shape.drop (p + c) := by
    rw [hb]; exact keptShape_blockMask (by lia)
  have h12 := inBounds_take_drop (p := p) (by rw [List.length_take]; lia) (hkept ▸ hk)
  have hlane := Storage.laneA_sortLanes SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le)
    _ _ _ a.buf hs (flatIndex_lt h12.1) (flatIndex_lt h12.2)
  have hred : Shape.size (reducedShape m a.shape) = blockMid a.shape p c := by
    rw [hb, reducedShape_blockMask (by lia)]
    rfl
  have hlen : (a.fiber m hm (reduceKept m keepdims j) hk).toList.length = blockMid a.shape p c := by
    simp only [toList, Array.length_toList, size_toArray, shape_fiber, hred]
  have hpos : ∀ k, k < blockMid a.shape p c → Storage.lanePos (blockMid a.shape p c)
      (blockInner a.shape p c) (flatIndex (a.shape.take p) ((reduceKept m keepdims j).take p))
      (flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p)) k <
      (Storage.toArray a.buf).size := fun k hk' => lanePos_lt_size_block a hm hb hk hk'
  have hfib : (a.fiber m hm (reduceKept m keepdims j) hk).toList =
      Storage.laneA (Storage.toArray a.buf) (blockMid a.shape p c) (blockInner a.shape p c)
        (flatIndex (a.shape.take p) ((reduceKept m keepdims j).take p))
        (flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p)) := by
    apply List.ext_getElem? 
    intro k
    by_cases hk' : k < blockMid a.shape p c
    · rw [getElem?_laneA hpos hk', List.getElem?_eq_getElem (by rw [hlen]; exact hk'),
        getElem_toList_fiber_block a m hm hb _ hk k (by rw [hlen]; exact hk') hk']
      exact (Array.getElem?_eq_getElem _).symm
    · rw [List.getElem?_eq_none (by rw [hlen]; lia), List.getElem?_eq_none (by
        rw [length_laneA hpos]; lia)]
  have hpos' : ∀ k, k < blockMid a.shape p c → Storage.lanePos (blockMid a.shape p c)
      (blockInner a.shape p c) (flatIndex (a.shape.take p) ((reduceKept m keepdims j).take p))
      (flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p)) k <
      (Storage.toArray (Storage.sortLanes SortOrder.le true _ _ _ a.buf hs)).size := by
    intro k hk'
    rw [← Storage.size_eq, Storage.size_sortLanes, Storage.size_eq]
    exact hpos k hk'
  rw [sortedList_eq, hfib, ← hlane]
  refine G_eq_of_getElem hG _ _ (length_laneA hpos') g fun k hk' => ?_
  have e := hg k hk'
  rw [← getElem?_laneA hpos' hk', List.getElem?_eq_getElem (by rw [length_laneA hpos']; exact hk')]
    at e
  exact (Option.some.inj e).symm

/-- The code of `reduceSorted` computes `reduceSorted`. -/
@[csimp] theorem reduceSorted_eq_reduceSortedImpl : @reduceSorted = @reduceSortedImpl := by
  funext α _ _ β _ F G hG a m hm keepdims
  unfold reduceSorted reduceSortedImpl
  dsimp only
  split
  · rename_i hb
    apply NDArray.ext (by simp)
    intro j hj hj'
    rw [getElem_reduce]
    rw [getElem_eq_toArray]
    simp only [toArray, Storage.toArray_ofFn, Array.getElem_ofFn]
    refine (reduceSorted_block F G hG a m hm keepdims hb j (by simpa using hj)
      (by rw [a.size_buf, size_eq_block]) _ fun k hk => ?_).symm
    rw [Storage.get_eq']
    exact Array.getElem?_eq_getElem _
  · congr 1
    funext f
    have hb1 : Storage.size f.buf = 1 * Storage.size f.buf * 1 := by simp
    have hsl : (Storage.toArray (Storage.sortLanes SortOrder.le true 1 (Storage.size f.buf) 1 f.buf
        hb1)).toList = f.toList.mergeSort SortOrder.le := by
      have := Storage.laneA_sortLanes SortOrder.le true (fun _ => SortOrder.isTotalPreorder_le) 1
        (Storage.size f.buf) 1 f.buf hb1 (q := 0) (r := 0) (by lia) (by lia)
      rw [Storage.laneA_flat _ (by rw [← Storage.size_eq, Storage.size_sortLanes]),
        Storage.laneA_flat _ (Storage.size_eq _).symm] at this
      exact this
    unfold sortedApply
    rw [sortedList_eq, ← hsl]
    dsimp only
    refine (G_eq_of_getElem hG _ _ (by rw [Array.length_toList, ← Storage.size_eq,
      Storage.size_sortLanes SortOrder.le true 1 (Storage.size f.buf) 1 f.buf hb1]) _
      fun k hk => ?_).symm
    simp [Storage.get_eq']

/-- NumPy's `median(a, axis, keepdims)`: the median of the entries along the axes `axis` (all of them
if `none`). `none` if an axis is out of range or repeated. -/
@[expose] def median? [Storage β] [MedianOps α β] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m => some (a.reduceSorted medianSorted (medianSortedAt (β := β)) medianSortedAt_eq m
      (length_axisMask h) keepdims)

/-- NumPy's `quantile(a, q, axis, keepdims)` for a scalar `q ∈ [0, 1]`, with the `linear` method.
`none` where NumPy raises: `q` outside `[0, 1]`, an axis out of range or repeated, or no entries
along the axes. -/
@[expose] def quantile? [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  if !validQuantile q then none
  else
    match h : axisMask a.ndim axis with
    | none => none
    | some m =>
      if Shape.size (reducedShape m a.shape) = 0 then none
      else some (a.reduceSorted (quantileSorted · q) (quantileSortedAt (β := β) q)
        (quantileSortedAt_eq q) m (length_axisMask h) keepdims)

/-- NumPy's `percentile(a, q, axis, keepdims)`: `quantile` at `q / 100`. -/
@[expose] def percentile? [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.quantile? (q / 100) axis keepdims

/-- The non-NaN entries of `a` sorted in NumPy's order. -/
@[expose] def sortedNonNaN [MedianOps α β] (a : NDArray α) : List α :=
  a.sortedList.filter fun x => !MedianOps.isNaN (β := β) x

/-- Whether NumPy's `nanmedian` takes its masked-array path: along given axes (not all of them),
when the reduced fibers have fewer than `600` entries. -/
@[expose] def nanmedianMasked (axis : Option (List Int)) (m : List Bool) (n : Nat) : Bool :=
  axis.isSome && m.any (· == false) && n < 600

/-- NumPy's `nanmedian(a, axis, keepdims)`: the median of the non-NaN entries of each fiber, NaN if
there are none (`medianSorted`, or `medianPairSorted` on NumPy's masked-array path). NaNs everywhere
for an empty array. `none` if an axis is out of range or repeated. -/
@[expose] def nanmedian? [Storage β] [MedianOps α β] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m =>
    if a.shape.size = 0 then some (full (reduceShape m a.shape keepdims) (MedianOps.nan α))
    else if nanmedianMasked axis m (Shape.size (reducedShape m a.shape)) then
      some (a.reduceSorted (fun xs => medianPairSorted (xs.filter fun x => !MedianOps.isNaN (β := β) x))
        (nonNaNAt (β := β) medianPairSortedAt) (nonNaNAt_eq _ _ medianPairSortedAt_eq) m
        (length_axisMask h) keepdims)
    else
      some (a.reduceSorted (fun xs => medianSorted (xs.filter fun x => !MedianOps.isNaN (β := β) x))
        (nonNaNAt (β := β) medianSortedAt) (nonNaNAt_eq _ _ medianSortedAt_eq) m
        (length_axisMask h) keepdims)

/-- NumPy's `nanquantile(a, q, axis, keepdims)` for a scalar `q ∈ [0, 1]` (method `linear`): the
quantile of the non-NaN entries of each fiber, NaN if there are none. NaNs everywhere for an empty
array. `none` where NumPy raises: `q` outside `[0, 1]`, or an axis out of range or repeated. (NumPy
also returns NaNs for an empty boolean array, which has no `QuantileOps`: that is `nanmedian?`.) -/
@[expose] def nanquantile? [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  if !validQuantile q then none
  else
    match h : axisMask a.ndim axis with
    | none => none
    | some m =>
      if a.shape.size = 0 then some (full (reduceShape m a.shape keepdims) (MedianOps.nan α))
      else
        some (a.reduceSorted (fun xs => quantileSorted (xs.filter fun x => !MedianOps.isNaN (β := β) x) q)
          (nonNaNAt (β := β) (quantileSortedAt q)) (nonNaNAt_eq _ _ (quantileSortedAt_eq q)) m
          (length_axisMask h) keepdims)

/-- NumPy's `nanpercentile(a, q, axis, keepdims)`: `nanquantile` at `q / 100`. -/
@[expose] def nanpercentile? [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.nanquantile? (q / 100) axis keepdims

end NDArray

end Numeric
