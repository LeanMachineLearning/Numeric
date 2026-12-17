/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Reduce
public import Numeric.Spec.NDArray.Reduce
public import Numeric.NDArray.Elementwise
public import Numeric.Spec.NDArray.Elementwise
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Elementwise
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Statistical functions

The statistical and searching reductions of the array API standard: `max`, `min`, `mean`, `var`,
`std`, `argmax`, `argmin`, and the accumulations `cumulativeSum` and `cumulativeProd`.

The reductions are instances of `NDArray.reduce`: the entry at `j` is a function of the fiber of `j`
(`getElem_reduce`, `getElem_reduceAxes`). Their specifications fix the order of evaluation, which
matters for floating-point numbers:

* `max` and `min` fold each fiber with `Scalar.maximum` and `Scalar.minimum` in row-major order,
  starting from its first entry, so that NaNs propagate. NumPy raises when a fiber is empty, since
  `maximum` has no identity: `max?` returns `none` then.
* `mean` sums each fiber as `sum` does, in NumPy's order (`meanAll`), and divides by its number of
  entries; `var` sums the squared deviations from the mean in the same order and divides by
  `max (n - correction) 0` (`varAll`); `std` is the square root of `var`. These are the sums of
  NumPy's `_mean` and `_var`, bit for bit.
* `argmax` and `argmin` return the position of the first maximum (minimum) in the fiber, in
  row-major order; a NaN counts as larger (smaller) than every number, so the position of the first
  NaN is returned if there is one, as in NumPy.
* `cumulativeSum` and `cumulativeProd` keep the shape, except that with `includeInitial` the axis
  gets one more entry. The entry at `j` folds the entries of the line through `j` along the axis
  whose coordinate is below `j[k]` (or at most `j[k]` without `includeInitial`), from the first
  one; the empty fold is `0` (or `1`). This is NumPy's order: the cumulative sum of `[-0.0]` is
  `[-0.0]`.

## Computation

`max`, `min`, `mean` and `var` use the kernels of `Numeric.NDArray.Reduce` when the reduced axes are
consecutive (`reduceFoldFirst`, `reduceRuns`, `reduceBlockWith`, `Storage.sumRunsRange`), and the
divisions are made in place (`mapInPlace`). `argmax` and `argmin` scan contiguous fibers with `Storage.argRange` when the
reduced axes are the last ones. The cumulative folds scan the columns of the blocks of rows in place
(`Storage.scanBlock`), keeping the running value in a register along a contiguous axis
(`Storage.scanLoop`).
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Folds of lists -/

section Lists

variable {α : Type u}

/-- Folds `f` over a list from its first element, or returns `init` for the empty list. This is the
order of NumPy's reductions and accumulations without an initial value (`NDArray.foldFirst`). -/
@[expose] def foldFirstList (f : α → α → α) (init : α) : List α → α
  | [] => init
  | x :: xs => xs.foldl f x

/-- The folds of the prefixes of a list, from the shortest: the entry at `i` is
`foldFirstList f init (l.take i)` (`getElem_scanFirst`). -/
@[expose] def scanFirst (f : α → α → α) (init : α) : List α → List α
  | [] => [init]
  | x :: xs => init :: xs.scanl f x

@[simp] theorem length_scanFirst (f : α → α → α) (init : α) (l : List α) :
    (scanFirst f init l).length = l.length + 1 := by
  cases l <;> simp [scanFirst]

/-- The step of `argBestList`: the state is the position of the best element so far, the best
element so far, and the position of the next element. -/
@[expose] def argBestStep (better : α → α → Bool) (acc : Nat × α × Nat) (y : α) : Nat × α × Nat :=
  if better y acc.2.1 then (acc.2.2, y, acc.2.2 + 1) else (acc.1, acc.2.1, acc.2.2 + 1)

/-- The position of the best element of a list: scanning from the first element, an element `y`
replaces the best element `b` so far when `better y b`. `0` for the empty list. -/
@[expose] def argBestList (better : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (xs.foldl (argBestStep better) (0, x, 1)).1

end Lists

namespace Scalar

variable {α : Type u} [LT α] [DecidableLT α] [BEq α]

/-- The order of NumPy's `argmax`: `y` replaces the maximum `b` so far when `y > b`, or when `y` is
NaN and `b` is not. -/
@[expose] def argmaxBetter (y b : α) : Bool := decide (b < y) || (!(y == y) && b == b)

/-- The order of NumPy's `argmin`: `y` replaces the minimum `b` so far when `y < b`, or when `y` is
NaN and `b` is not. -/
@[expose] def argminBetter (y b : α) : Bool := decide (y < b) || (!(y == y) && b == b)

end Scalar

/-! ### Kernels of the cumulative folds -/

namespace Storage

variable {α : Type u} [Storage α]

/-- One step of `shiftRange`: replaces `out[q]` by `f out[p] out[q]`. -/
@[inline] def shiftStep {N : Nat} (f : α → α → α) (q p : Nat) (hq : q < N) (hp : p < N)
    (out : {c : Buf α // size c = N}) : {c : Buf α // size c = N} :=
  ⟨set out.1 q (f (get out.1 p (by rw [out.2]; exact hp)) (get out.1 q (by rw [out.2]; exact hq)))
    (by rw [out.2]; exact hq), by rw [size_set, out.2]⟩

/-- The loop of `shiftRange`, with `USize` counters: `shiftStep` at the positions `q, q + 1, …`
below `qEnd`, reading the positions `p, p + 1, …` (`shiftLoop_eq_fold`). -/
@[specialize] def shiftLoop {N : Nat} (f : α → α → α) (hN : N < USize.size) (qEnd : USize)
    (hqEnd : qEnd.toNat ≤ N) (q p : USize) (hp : p.toNat + (qEnd.toNat - q.toNat) ≤ N)
    (out : {c : Buf α // size c = N}) : {c : Buf α // size c = N} :=
  if h : q < qEnd then
    have hq : q.toNat < qEnd.toNat := USize.lt_iff_toNat_lt.1 h
    shiftLoop f hN qEnd hqEnd (q + 1) (p + 1) (by
        rw [USize.toNat_add_one_of_lt (by lia), USize.toNat_add_one_of_lt (by lia)]
        lia)
      (shiftStep f q.toNat p.toNat (by lia) (by lia) out)
  else out
termination_by qEnd.toNat - q.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by lia)]
  lia

/-- The loop of `shiftRange` when it scans the range (`pb + 1 = qb`), with a `USize` counter:
the entry written last is kept in `acc` instead of being read back (`scanLoop_eq_fold`). -/
@[specialize] def scanLoop {N : Nat} (f : α → α → α) (hN : N < USize.size) (qEnd : USize)
    (hqEnd : qEnd.toNat ≤ N) (q : USize) (acc : α) (out : {c : Buf α // size c = N}) :
    {c : Buf α // size c = N} :=
  if h : q < qEnd then
    have hq : q.toNat < qEnd.toNat := USize.lt_iff_toNat_lt.1 h
    let acc' := f acc (get out.1 q.toNat (by rw [out.2]; lia))
    scanLoop f hN qEnd hqEnd (q + 1) acc'
      ⟨set out.1 q.toNat acc' (by rw [out.2]; lia), by rw [size_set, out.2]⟩
  else out
termination_by qEnd.toNat - q.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by lia)]
  lia

/-- For `i < len` in order, replaces `out[qb + i]` by `f out[pb + i] out[qb + i]`, in place when
`out` is not shared (`shiftRange_eq_fold`). With `pb < qb`, it reads entries it has already
replaced: with `pb + 1 = qb`, it scans the range (`scanLoop`). -/
@[inline] def shiftRange {N : Nat} (f : α → α → α) (qb pb len : Nat) (hq : qb + len ≤ N)
    (hp : pb + len ≤ N) (out : {c : Buf α // size c = N}) : {c : Buf α // size c = N} :=
  if hN : N < USize.size then
    if hs : pb + 1 = qb ∧ 0 < len then
      scanLoop f hN (qb + len).toUSize (by rw [USize.toNat_ofNat_of_lt' (by lia)]; exact hq)
        qb.toUSize (get out.1 pb (by rw [out.2]; lia)) out
    else
      shiftLoop f hN (qb + len).toUSize (by rw [USize.toNat_ofNat_of_lt' (by lia)]; exact hq)
        qb.toUSize pb.toUSize (by
          rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia),
            USize.toNat_ofNat_of_lt' (by lia)]
          lia) out
  else Nat.fold len (fun i _ out => shiftStep f (qb + i) (pb + i) (by lia) (by lia) out) out

/-- The step of `scanBlock` for block `o`: a single `shiftRange` over the rows
`tStart, …, L - 1` of the block, since the entry above an entry is `inner` positions before it. -/
@[inline] def scanBlockStep (f : α → α → α) (outer L inner tStart : Nat) (o : Nat) (ho : o < outer)
    (out : {c : Buf α // size c = outer * L * inner}) : {c : Buf α // size c = outer * L * inner} :=
  if h : tStart < L then
    shiftRange f ((o * L + tStart) * inner) ((o * L + (tStart - 1)) * inner)
      ((L - tStart) * inner) (Nat.mul_add_mul_add_mul_le_mul_mul ho (by lia)) (Nat.mul_add_mul_add_mul_le_mul_mul ho (by lia)) out
  else out

/-- The scans along the rows of `out`, in place, viewed as `outer` blocks of `L` rows of `inner`
entries: in each block, the entries of the rows `tStart, …, L - 1` are replaced in order by `f` of
the entry above them, in the previous row, and themselves (`toArray_scanBlock`). -/
@[inline] def scanBlock (f : α → α → α) (outer L inner tStart : Nat) (_ht : 1 ≤ tStart)
    (out : Buf α) (hout : size out = outer * L * inner) : Buf α :=
  (ufold outer (scanBlockStep f outer L inner tStart)
    (⟨out, hout⟩ : {c : Buf α // size c = outer * L * inner})).1

theorem size_scanBlock (f : α → α → α) (outer L inner tStart : Nat) (ht : 1 ≤ tStart)
    (out : Buf α) (hout : size out = outer * L * inner) :
    size (scanBlock f outer L inner tStart ht out hout) = outer * L * inner := by
  unfold scanBlock
  exact Subtype.property (p := fun c => size c = outer * L * inner) _

/-- The position in `b` of the best entry at the positions `p, …, pEnd - 1`, scanning from the
best entry `best` so far, at the position `bp`: an entry `x` replaces it when `better x best`. The
loop keeps the best entry and its position as `USize` and unboxed values (`argLoop_eq_foldl`). -/
@[specialize] def argLoop (better : α → α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) (p bp : USize) (best : α) : USize :=
  if h : p < pEnd then
    have hp : p.toNat < pEnd.toNat := USize.lt_iff_toNat_lt.1 h
    let x := get b p.toNat (by lia)
    if better x best then argLoop better b pEnd hEnd (p + 1) p x
    else argLoop better b pEnd hEnd (p + 1) bp best
  else bp
termination_by pEnd.toNat - p.toNat
decreasing_by
  all_goals
    rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
    lia

/-- The position, from `lo`, of the best entry of `b` at the positions `lo, …, lo + len - 1`:
`argBestList` of these entries (`argRange_eq`). -/
@[inline] def argRange (better : α → α → Bool) (b : Buf α) (lo len : Nat) (h : lo + len ≤ size b)
    (hlen : 0 < len) : Nat :=
  if hs : lo + len < USize.size then
    (argLoop better b (lo + len).toUSize (by rw [USize.toNat_ofNat_of_lt' hs]; exact h)
      (lo + 1).toUSize lo.toUSize (get b lo (by lia))).toNat - lo
  else argBestList better (List.ofFn fun r : Fin len => get b (lo + r) (by lia))

end Storage

theorem blockMid_one {s : Shape} {k : Nat} (hk : k < s.length) : blockMid s k 1 = s[k] := by
  rw [blockMid, List.drop_eq_getElem_cons hk, List.take_succ_cons, List.take_zero, size_cons,
    size_nil, Nat.mul_one]

theorem size_set_eq_block {s : Shape} {k : Nat} (hk : k < s.length) (x : Nat) :
    Shape.size (s.set k x) = blockOuter s k * x * blockInner s k 1 := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte]
  rw [show List.take k s ++ x :: List.drop (k + 1) s = List.take k s ++ [x] ++ List.drop (k + 1) s
    by simp, size_append, size_append]
  simp [blockOuter, blockInner]

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- Reduces with `φ` the axes `axis` (all of them if `none`), like `reduceAxes`, but returns `none`
if an axis is out of range or repeated, or if the fibers are empty: NumPy's reductions without
identity (`maximum`, `argmax`, …) raise then. -/
@[specialize] def reduceNonempty? (φ : NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduce φ m (length_axisMask h) keepdims)

/-- Applies `f` to every entry, in place when the buffer of `a` is not shared. -/
@[inline] def mapInPlace (f : α → α) (a : NDArray α) : NDArray α where
  shape := a.shape
  buf := Storage.mapSame f a.buf
  size_buf := by rw [Storage.size_eq, Storage.toArray_mapSame, Array.size_map, ← Storage.size_eq,
    a.size_buf]

/-- Folds each fiber along the axes `axis` (all of them if `none`) with `f` from its first entry, like
`reduceNonempty? (·.foldFirst f init)`, without building the fibers (`reduceFoldFirst`). Returns
`none` if an axis is out of range or repeated, or if the fibers are empty. -/
@[specialize] def reduceFoldFirstNonempty? (f : α → α → α) (init : α) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduceFoldFirst f init m (length_axisMask h) keepdims)

/-! ### Maximum and minimum -/

section MaxMin

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α]

/-- The maximum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.maximum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. -/
@[specialize] def max? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? Scalar.maximum default axis keepdims

/-- The minimum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.minimum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. -/
@[specialize] def min? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? Scalar.minimum default axis keepdims

/-- The maximum of the entries along the axes `axis`, as `max?`. Panics if an axis is out of range
or repeated, or if the fibers are empty. -/
def max (a : NDArray α) (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match a.max? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axes {axis}, or empty reduction, for an array of shape {a.shape}"

/-- The minimum of the entries along the axes `axis`, as `min?`. Panics if an axis is out of range
or repeated, or if the fibers are empty. -/
def min (a : NDArray α) (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match a.min? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axes {axis}, or empty reduction, for an array of shape {a.shape}"

end MaxMin

/-! ### Position of the maximum and of the minimum -/

/-- The mask of the axis argument of `argmax` and `argmin`: `none` reduces all axes. As in NumPy, a
0-dimensional array counts as a 1-dimensional one for the axis, which can then be `0` or `-1`. -/
@[expose] def argAxisMask (ndim : Nat) (axis : Option Int) : Option (List Bool) :=
  match axis with
  | none => axisMask ndim none
  | some k => if ndim = 0 ∧ (k = 0 ∨ k = -1) then axisMask 0 none else axisMask ndim (some [k])

theorem length_argAxisMask {ndim : Nat} {axis : Option Int} {m : List Bool}
    (h : argAxisMask ndim axis = some m) : m.length = ndim := by
  unfold argAxisMask at h
  split at h
  · exact length_axisMask h
  · split at h
    · rename_i hk
      rw [hk.1]
      exact length_axisMask h
    · exact length_axisMask h

/-- Reduces with `φ` along the axis `axis` (all axes, in row-major order, if `none`), as `argmax`
and `argmin` do. Returns `none` if the axis is out of range or if the fibers are empty. -/
@[specialize] def reduceArg? (φ : NDArray α → Nat) (a : NDArray α) (axis : Option Int := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  match h : argAxisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduce φ m (length_argAxisMask h) keepdims)

section ArgMaxMin

variable [LT α] [DecidableLT α] [BEq α]

/-- The reduction with `argBestList better` along the trailing axes `p ≤ k < p + c` (`hb`, with
`inner = 1`): the fibers are contiguous in the buffer of `a`, scanned by `Storage.argRange`. -/
@[specialize] def reduceArgBlock (better : α → α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (hn : 0 < blockMid a.shape p c) : NDArray Nat where
  shape := reduceShape m a.shape keepdims
  buf := Storage.ofFn (blockOuter a.shape p) fun o =>
    Storage.argRange better a.buf (o * blockMid a.shape p c) (blockMid a.shape p c) (by
      have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c) o.2
      rw [a.size_buf, size_eq_block a.shape p c, h1, Nat.mul_one]
      exact this) hn
  size_buf := by
    rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1, Nat.mul_one]

/-- `reduceArg? (argBestList better ·.toList)`, computed without building the fibers when the
reduced axes are the last ones (`reduceArgBlock`). -/
@[specialize] def reduceArgBest? (better : α → α → Bool) (a : NDArray α) (axis : Option Int := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  match h : argAxisMask a.ndim axis with
  | none => none
  | some m =>
    if hz : (reducedShape m a.shape).size = 0 then none
    else
      let pc := maskBlock m
      if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) ∧
          blockInner a.shape pc.1 pc.2 = 1 then
        some (a.reduceArgBlock better m (length_argAxisMask h) keepdims pc.1 pc.2 hb.1 hb.2 (by
          have hl := le_length_of_eq_blockMask hb.1
          have hm' : m.length = a.shape.length := length_argAxisMask h
          have : reducedShape m a.shape = (a.shape.drop pc.1).take pc.2 := by
            rw [hb.1]; exact reducedShape_blockMask (by lia)
          rw [this] at hz
          exact Nat.pos_of_ne_zero hz))
      else some (a.reduce (argBestList better ·.toList) m (length_argAxisMask h) keepdims)

/-- The position of the first maximum along the axis `axis`, in each fiber; with `axis = none`, the
position in the row-major order of all the entries. A NaN counts as larger than every number, so the
first NaN wins (`Scalar.argmaxBetter`). Returns `none` if the axis is out of range or if the fibers
are empty, where NumPy raises. -/
@[specialize] def argmax? (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) :
    Option (NDArray Nat) :=
  a.reduceArgBest? Scalar.argmaxBetter axis keepdims

/-- The position of the first minimum along the axis `axis`, in each fiber; with `axis = none`, the
position in the row-major order of all the entries. A NaN counts as smaller than every number, so
the first NaN wins (`Scalar.argminBetter`). Returns `none` if the axis is out of range or if the
fibers are empty, where NumPy raises. -/
@[specialize] def argmin? (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) :
    Option (NDArray Nat) :=
  a.reduceArgBest? Scalar.argminBetter axis keepdims

/-- The position of the first maximum along the axis `axis`, as `argmax?`. Panics if the axis is out
of range or if the fibers are empty. -/
def argmax (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) : NDArray Nat :=
  match a.argmax? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axis {axis}, or empty sequence, for an array of shape {a.shape}"

/-- The position of the first minimum along the axis `axis`, as `argmin?`. Panics if the axis is out
of range or if the fibers are empty. -/
def argmin (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) : NDArray Nat :=
  match a.argmin? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axis {axis}, or empty sequence, for an array of shape {a.shape}"

end ArgMaxMin

/-! ### Mean, variance and standard deviation -/

section Mean

variable [FloatOps α] [Add α] [Div α] [Zero α] [PairwiseSumOps α]

/-- The mean of the entries of `a`, a fiber of a reduction whose runs have `L` entries
(`runLength`), as NumPy computes it: their sum in NumPy's order (`sumRuns L L`), divided by their
number. NaN if there are none (`0 / 0`). -/
@[expose] def meanAll (L : Nat) (a : NDArray α) : α :=
  sumRuns L L a.toList / FloatOps.ofNat a.size

/-- The mean of the entries along the axes of the mask `m`: the sums of the fibers in NumPy's order
(`reduceRuns`), each divided by the number of entries of a fiber. -/
@[specialize] def meanMask (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) : NDArray α :=
  (a.reduceRuns id none m hm keepdims).mapInPlace
    (· / FloatOps.ofNat (reducedShape m a.shape).size)

/-- The mean of the entries along the axes `axis` (all of them if `none`), as NumPy computes it:
`meanAll (runLength m a.shape)` of each fiber, the sum of the fiber as by `sum`, divided by its
number of entries. Panics if an axis is out of range or repeated. NumPy's `mean` of an integer array
sums it in `float64`, with a cast: converted to `float64` first, it is summed as by `sum` instead,
which differs only for runs of more than `bufferSize` entries whose sum is rounded. -/
@[specialize] def mean (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.meanMask m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [PairwiseSumOps α] [LT α]
  [DecidableLT α] [BEq α]

/-- The variance of the entries of `a`, a fiber of a reduction whose runs have `L` entries
(`runLength`), with the correction `c`, as NumPy computes it: the squares `(x - μ) * (x - μ)` of the
deviations from the mean `μ = meanAll L a`, summed in NumPy's order (`sumRuns L L`), divided by
`max (n - c) 0`, where `n` is the number of entries. -/
@[expose] def varAll (L : Nat) (a : NDArray α) (c : α) : α :=
  let μ := a.meanAll L
  sumRuns L L (a.toList.map fun x => (x - μ) * (x - μ)) /
    Scalar.maximum (FloatOps.ofNat a.size - c) 0

omit [PairwiseSumOps α] in
/-- The means of the fibers along the block of axes `p ≤ k < p + c` (`hb`), added one by one: their
sums (`reduceBlockWith`), each divided by the number of entries of a fiber. This is NumPy's order
when the block is followed by an axis of length other than `1`. -/
@[specialize] def meanBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) : NDArray α :=
  (a.reduceBlockWith m hm keepdims p c hb 0 (blockMid a.shape p c) (by lia)
    (Storage.ofFn _ fun _ => 0) (Storage.size_ofFn _ _) fun _ _ acc x => acc + x).mapInPlace
      (· / FloatOps.ofNat (blockMid a.shape p c))

omit [Sub α] [Mul α] [PairwiseSumOps α] [LT α] [DecidableLT α] [BEq α] in
theorem size_buf_meanBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) :
    Storage.size (a.meanBlock m hm keepdims p c hb).buf =
      blockOuter a.shape p * blockInner a.shape p c := by
  rw [(a.meanBlock m hm keepdims p c hb).size_buf]
  exact size_reduceShape_block hm hb keepdims

/-- The means of the fibers along the block of axes `p ≤ k < p + c` followed by axes of length `1`
only, in NumPy's order: their sums (`reduceRunsBlock`), each divided by the number of entries of a
fiber. -/
@[specialize] def meanRunsBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) : NDArray α :=
  (a.reduceRunsBlock id none m hm keepdims p c hb h1).mapInPlace
    (· / FloatOps.ofNat (blockMid a.shape p c))

omit [Sub α] [Mul α] [LT α] [DecidableLT α] [BEq α] in
theorem size_buf_meanRunsBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) :
    Storage.size (a.meanRunsBlock m hm keepdims p c hb h1).buf = blockOuter a.shape p := by
  rw [(a.meanRunsBlock m hm keepdims p c hb h1).size_buf]
  show Shape.size (reduceShape m a.shape keepdims) = _
  rw [size_reduceShape_block hm hb keepdims, h1, Nat.mul_one]

/-- The variances along the block of axes `p ≤ k < p + c` followed by axes of length `1` only, with
the correction `corr`: each fiber is a contiguous range of the buffer of `a`; the means are
computed by `meanRunsBlock`, then the sums of the squared deviations by `Storage.sumRunsRange`. -/
@[specialize] def varRunsBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (corr : α) : NDArray α where
  shape := reduceShape m a.shape keepdims
  buf := Storage.ofFn (blockOuter a.shape p) fun o =>
    let y := Storage.get (a.meanRunsBlock m hm keepdims p c hb h1).buf o (by
      rw [size_buf_meanRunsBlock]; exact o.2)
    Storage.sumRunsRange (blockMid a.shape p c) (blockMid a.shape p c) (fun x => (x - y) * (x - y))
        a.buf (o * blockMid a.shape p c) (blockMid a.shape p c) (by
          have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c) o.2
          rw [a.size_buf, size_eq_block a.shape p c, h1, Nat.mul_one]
          exact this) /
      Scalar.maximum (FloatOps.ofNat (blockMid a.shape p c) - corr) 0
  size_buf := by
    rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1, Nat.mul_one]

/-- The variance of the entries along the axes of the mask `m`, with the correction `c`:
`varAll (runLength m a.shape)` of each fiber. When the reduced axes are consecutive, the fibers are
not built: followed by axes of length `1` only, the fibers are contiguous (`varRunsBlock`);
otherwise the means are computed by `meanBlock`, then the sums of the squared deviations
(`reduceBlockWith`), adding the entries one by one as NumPy does then. -/
@[specialize] def varMask (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (c : α)
    (keepdims : Bool) : NDArray α :=
  let pc := maskBlock m
  if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
    if h1 : blockInner a.shape pc.1 pc.2 = 1 then
      a.varRunsBlock m hm keepdims pc.1 pc.2 hb h1 c
    else
      let μ := a.meanBlock m hm keepdims pc.1 pc.2 hb
      (a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 (blockMid a.shape pc.1 pc.2) (by lia)
        (Storage.ofFn _ fun _ => 0) (Storage.size_ofFn _ _) fun q hq acc x =>
          let y := Storage.get μ.buf q (by rw [size_buf_meanBlock]; exact hq)
          acc + (x - y) * (x - y)).mapInPlace
        (· / Scalar.maximum (FloatOps.ofNat (blockMid a.shape pc.1 pc.2) - c) 0)
  else a.reduce (varAll (runLength m a.shape) · c) m hm keepdims

/-- The variance of the entries along the axes `axis` (all of them if `none`), with the correction
`correction` (NumPy's `ddof`), as NumPy computes it: `varAll (runLength m a.shape)` of each fiber.
Panics if an axis is out of range or repeated. -/
@[specialize] def var (a : NDArray α) (axis : Option (List Int) := none) (correction : α := 0)
    (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.varMask m (length_axisMask h) correction keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The standard deviation of the entries along the axes `axis` (all of them if `none`), with the
correction `correction`: the square root of `var`. Panics if an axis is out of range or
repeated. -/
def std (a : NDArray α) (axis : Option (List Int) := none) (correction : α := 0)
    (keepdims : Bool := false) : NDArray α :=
  (a.var axis correction keepdims).sqrt

end Var

/-! ### Cumulative sums and products -/

theorem inBounds_set_of_lt {j : List Nat} {s : Shape} {k x t : Nat} (hk : k < s.length)
    (h : InBounds j (s.set k x)) (ht : t < s[k]) : InBounds (j.set k t) s := by
  have := h.set_set (n := s[k]) ht
  rwa [List.set_getElem_self] at this

theorem lt_length_of_inBounds_set {j : List Nat} {s : Shape} {k x : Nat} (hk : k < s.length)
    (h : InBounds j (s.set k x)) : k < j.length := by
  rw [h.length_eq, List.length_set]
  exact hk

/-- The entries of `a` along the axis `k` through the multi-index `j`: the list of the
`a[j.set k i]` for `i < a.shape[k]`. Only the coordinates of `j` other than `k` matter. -/
@[expose] def line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) : List α :=
  List.ofFn fun i : Fin (a.shape[k]'hk) => a[j.set k i]'(inBounds_set_of_lt hk hj i.2)

@[simp] theorem length_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) : (a.line k hk j hj).length = a.shape[k]'hk := by
  simp [line]

/-- The shape of a cumulative fold along the axis `k`: one more entry along `k` with
`includeInitial`. -/
@[expose] def cumulativeShape (s : Shape) (k : Nat) (hk : k < s.length) (includeInitial : Bool) : Shape :=
  s.set k (if includeInitial then s[k] + 1 else s[k])

theorem inBounds_set_zero_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) : InBounds (j.set k 0) (s.set k 1) :=
  InBounds.set_set (s := s) (k := k) hj Nat.one_pos

/-- The buffer of a cumulative fold with `includeInitial` before the scans of `Storage.scanBlock`:
in each of the `outer` blocks, a row of `init`, then the `L` rows of the block of `a`. It is built
block by block: a block of `a` is contiguous. -/
@[inline] def withInitialRows (a : NDArray α) (init : α) (outer L inner : Nat)
    (h : a.shape.size = outer * L * inner) : Storage.Buf α :=
  Storage.ofFn2 outer ((L + 1) * inner)
    (fun o ho => (⟨o * L * inner, by
      have := Nat.mul_add_le_mul_of_lt (n := L * inner) ho
      rw [a.size_buf, h, Nat.mul_assoc, Nat.mul_assoc]
      exact this⟩ : {x : Nat // x + L * inner ≤ Storage.size a.buf}))
    fun x k hk => if hki : k < inner then init
      else Storage.get a.buf (x.1 + (k - inner)) (by
        have := x.2
        rw [Nat.succ_mul] at hk
        lia)

/-- The cumulative fold of `f` along the axis `k`: the shape is that of `a`, with one more entry
along `k` with `includeInitial`; the entry at `j` folds the first `j[k]` entries (`j[k] + 1`
without `includeInitial`) of the line of `a` through `j` along `k`, from the first one, and is
`init` for an empty prefix (`getElem_cumulative`).

The entries of `a` form `outer` blocks of `L = a.shape[k]` rows of `inner` entries, and the lines
along `k` are the columns of the blocks. The columns are scanned in place (`Storage.scanBlock`), in
the buffer of `a` (copied if it is shared), or, with `includeInitial`, in a copy with a row of
`init` at the start of each block. -/
@[specialize] def cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool := false) : NDArray α :=
  if hi : includeInitial = true then
    { shape := cumulativeShape a.shape k hk includeInitial
      buf := Storage.scanBlock f (blockOuter a.shape k) (a.shape[k] + 1) (blockInner a.shape k 1) 2
        (by lia) (a.withInitialRows init (blockOuter a.shape k) (a.shape[k]) (blockInner a.shape k 1)
          (by rw [size_eq_block a.shape k 1, blockMid_one hk]))
        (by simp [withInitialRows, Storage.size_eq, Nat.mul_assoc])
      size_buf := by
        rw [Storage.size_scanBlock]
        simp only [cumulativeShape, hi, ↓reduceIte]
        rw [size_set_eq_block hk] }
  else
    { shape := cumulativeShape a.shape k hk includeInitial
      buf := Storage.scanBlock f (blockOuter a.shape k) (a.shape[k]) (blockInner a.shape k 1) 1
        (Nat.le_refl _) a.buf (by rw [a.size_buf, size_eq_block a.shape k 1, blockMid_one hk])
      size_buf := by
        rw [Storage.size_scanBlock]
        simp only [cumulativeShape, hi, Bool.false_eq_true, ↓reduceIte]
        rw [size_set_eq_block hk] }

/-- The cumulative sum along the axis `k`: the entry at `j` is the sum of the entries of the line
through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), in order from the first
one; `0` for an empty sum. As in NumPy, the cumulative sum of `[-0.0]` is `[-0.0]`. -/
@[specialize] def cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool := false) : NDArray α :=
  a.cumulative (· + ·) 0 k hk includeInitial

/-- The cumulative product along the axis `k`: the entry at `j` is the product of the entries of
the line through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), in order from the
first one; `1` for an empty product. -/
@[specialize] def cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool := false) : NDArray α :=
  a.cumulative (· * ·) 1 k hk includeInitial

/-- The axis of a cumulative fold given as in the array API: `none` is allowed for arrays with at
most one axis. A 0-dimensional array counts as a 1-dimensional array of length `1`, as in NumPy. -/
@[expose] def cumulativeAxis? (ndim : Nat) (axis : Option Int) : Option Nat :=
  match axis with
  | none => if ndim ≤ 1 then some 0 else none
  | some k => normalizeAxis (Nat.max ndim 1) k

/-- The array itself if it has an axis, otherwise the 1-dimensional array of its entry: NumPy's
accumulations treat a 0-dimensional array as a 1-dimensional one. -/
def atLeast1d (a : NDArray α) : NDArray α :=
  if h : a.ndim = 0 then a.reshape [1] (by simp [List.eq_nil_of_length_eq_zero h]) else a

/-- The cumulative fold of `f` along the axis `axis`, given as in the array API, or `none` if the
axis is invalid. A 0-dimensional array is first made 1-dimensional (`atLeast1d`), as in NumPy. -/
@[specialize] def cumulative? (f : α → α → α) (init : α) (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  match cumulativeAxis? a.atLeast1d.ndim axis with
  | none => none
  | some k =>
    if hk : k < a.atLeast1d.ndim then some (a.atLeast1d.cumulative f init k hk includeInitial)
    else none

/-- The cumulative sum along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
@[specialize] def cumulativeSum? [Add α] [Zero α] (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  a.cumulative? (· + ·) 0 axis includeInitial

/-- The cumulative product along the axis `axis`, given as in the array API, or `none` if the axis
is invalid (`cumulative?`). -/
@[specialize] def cumulativeProd? [Mul α] [One α] (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  a.cumulative? (· * ·) 1 axis includeInitial

/-! ### Cumulative sums and products in another type -/

/-- The cumulative sum along the axis `k` of the entries converted by `f`: the cumulative sum of
`a.map f` (`getElem_cumulativeSumMap`). This is NumPy's `cumulative_sum` with `dtype`, where `f`
is the cast to the `dtype`: NumPy converts each entry, then adds it to the running sum. -/
@[specialize] def cumulativeSumMap [Add β] [Zero β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray β :=
  (a.map f).cumulativeSum k hk includeInitial

/-- The cumulative product along the axis `k` of the entries converted by `f`: the cumulative
product of `a.map f` (`getElem_cumulativeProdMap`). This is NumPy's `cumulative_prod` with
`dtype`, where `f` is the cast to the `dtype`. -/
@[specialize] def cumulativeProdMap [Mul β] [One β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray β :=
  (a.map f).cumulativeProd k hk includeInitial

/-- `cumulativeSumMap` along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
@[specialize] def cumulativeSumMap? [Add β] [Zero β] (f : α → β) (a : NDArray α)
    (axis : Option Int := none) (includeInitial : Bool := false) : Option (NDArray β) :=
  (a.map f).cumulativeSum? axis includeInitial

/-- `cumulativeProdMap` along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
@[specialize] def cumulativeProdMap? [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option Int := none) (includeInitial : Bool := false) : Option (NDArray β) :=
  (a.map f).cumulativeProd? axis includeInitial

end NDArray

end Numeric
