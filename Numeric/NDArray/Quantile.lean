/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.NDArray.Sort
public import Numeric.Properties.NDArray.Reduce
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort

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

These operations are compositions of `reduce` and `sortBy`, exposed so that the kernel evaluates
them where their arithmetic reduces.
-/

public section

universe u

namespace Numeric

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

namespace NDArray

variable [Storage α] [SortOrder α]

/-- The entries of `a` sorted in NumPy's order, as a list (`sortedList_eq`). -/
@[expose] def sortedList (a : NDArray α) : List α :=
  (a.flatten.sortBy SortOrder.le 0 (by simp [flatten, reshape, ndim])).toList

/-- NumPy's `median(a, axis, keepdims)`: the median of the entries along the axes `axis` (all of them
if `none`). `none` if an axis is out of range or repeated. -/
@[expose] def median? [Storage β] [MedianOps α β] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m => some (a.reduce (fun f => medianSorted f.sortedList) m (length_axisMask h) keepdims)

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
      else some (a.reduce (fun f => quantileSorted f.sortedList q) m (length_axisMask h) keepdims)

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
      some (a.reduce (fun f => medianPairSorted (sortedNonNaN (β := β) f)) m (length_axisMask h)
        keepdims)
    else
      some (a.reduce (fun f => medianSorted (sortedNonNaN (β := β) f)) m (length_axisMask h)
        keepdims)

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
        some (a.reduce (fun f => quantileSorted (sortedNonNaN (β := β) f) q) m (length_axisMask h)
          keepdims)

/-- NumPy's `nanpercentile(a, q, axis, keepdims)`: `nanquantile` at `q / 100`. -/
@[expose] def nanpercentile? [Storage β] [QuantileOps α β] (a : NDArray α) (q : Float)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.nanquantile? (q / 100) axis keepdims

end NDArray

end Numeric
