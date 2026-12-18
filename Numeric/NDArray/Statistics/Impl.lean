/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Statistics.Defs
public import Numeric.NDArray.Reduce
public import Numeric.NDArray.Scan
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Fiber.Impl
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce.Impl
import all Numeric.NDArray.Scan

/-!
# The code of the statistical functions

The twins of the specifications of `Numeric.NDArray.Statistics`, which the `@[csimp]` theorems
there substitute in compiled code, and their kernels:

* `mapInPlaceImpl` applies a function to every entry, in place when the buffer is not shared.
* `reduceFoldFirstUntilImpl?`, and `maxImpl?` and `minImpl?` with it, fold the contiguous fibers
  with `reduceFoldFirstUntilImpl`, which skips the runs of entries that leave the running value
  unchanged (the entries below the running maximum, for `max?`) and stops once no entry can change
  it (a NaN, for `max?`; `true`, for the maximum of booleans).
* `reduceArgBestUntilImpl?`, and `reduceArgBestImpl?` with it, scans the fibers in place: with
  `Storage.argRange` when the reduced axes are the last ones, so that the fibers are contiguous
  (`reduceArgBlock`), skipping the runs of entries that are not better than the best one so far and
  stopping at an entry than which no entry is better (`true`, for `argmax` of booleans), and with
  `Storage.argStride` otherwise, reading every `inner`-th entry (`reduceArgStride`).
* `meanMaskImpl` and `varMaskImpl` use the kernels of the sums when the reduced axes are
  consecutive (`reduceRuns`, `reduceRunsBlock`, `reduceBlockWith`, `Storage.sumRunsRange`), with the
  divisions made in place (`meanBlock`, `meanRunsBlock`, `varRunsBlock`).
* `cumulativeImpl` scans the columns of the blocks of rows in place (`Storage.scanBlock`), keeping
  the running value in a register along a contiguous axis (`Storage.scanLoop`); with
  `includeInitial`, it scans a copy of the buffer with a row of `init` at the start of each block
  (`withInitialRows`).

The definitions shared with the specifications (`argAxisMask`, `meanAll`, `varAll`) are in
`Numeric.NDArray.Statistics.Defs`. The longer theorems about this code are in
`Numeric.Properties.NDArray.Statistics.Impl`.
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The code of `mapInPlace`: applies `f` to every entry, in place when the buffer of `a` is not
shared. -/
@[inline] def mapInPlaceImpl (f : α → α) (a : NDArray α) : NDArray α where
  shape := a.shape
  buf := Storage.mapSame f a.buf
  size_buf := by rw [Storage.size_eq, Storage.toArray_mapSame, Array.size_map, ← Storage.size_eq,
    a.size_buf]

@[simp] theorem shape_mapInPlaceImpl (f : α → α) (a : NDArray α) :
    (a.mapInPlaceImpl f).shape = a.shape := by
  rfl

section MaxMin

/-- The code of `reduceFoldFirstUntil?`: the checks of `reduceFoldFirstNonempty?`, then
`reduceFoldFirstUntilImpl`, which skips the entries `x` with `skip acc x` and stops once
`stop acc`. -/
@[specialize] def reduceFoldFirstUntilImpl? (f : α → α → α) (skip : α → α → Bool) (stop : α → Bool)
    (_hskip : ∀ acc x, skip acc x = true → f acc x = acc)
    (_hstop : ∀ acc x, stop acc = true → f acc x = acc) (init : α) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduceFoldFirstUntilImpl f skip stop init m (length_axisMask h) keepdims)

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α]

/-- The code of `max?`: `reduceFoldFirstUntilImpl?` with `Scalar.maximum`, which skips the entries
below the running maximum and stops at a NaN. -/
@[specialize] def maxImpl? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstUntilImpl? Scalar.maximum (fun acc x => decide (x < acc)) (fun acc => !(acc == acc))
    (fun acc x h => by simp only [Scalar.maximum, h, Bool.true_or, ↓reduceIte])
    (fun acc x h => by simp only [Scalar.maximum, h, Bool.or_true, ↓reduceIte]) default axis keepdims

/-- The code of `min?`: `reduceFoldFirstUntilImpl?` with `Scalar.minimum`, which skips the entries
above the running minimum and stops at a NaN. -/
@[specialize] def minImpl? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstUntilImpl? Scalar.minimum (fun acc x => decide (acc < x)) (fun acc => !(acc == acc))
    (fun acc x h => by simp only [Scalar.minimum, h, Bool.true_or, ↓reduceIte])
    (fun acc x h => by simp only [Scalar.minimum, h, Bool.or_true, ↓reduceIte]) default axis keepdims

end MaxMin

section ArgMaxMin

/-- The reduction with `argBestList better` along the trailing axes `p ≤ k < p + c` (`hb`, with
`inner = 1`): the fibers are contiguous in the buffer of `a`, scanned by `Storage.argRange`, which
stops at an entry `x` with `stop x`. -/
@[specialize] def reduceArgBlock (better : α → α → Bool) (stop : α → Bool) (a : NDArray α)
    (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat)
    (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1)
    (hn : 0 < blockMid a.shape p c) : NDArray Nat where
  shape := reduceShape m a.shape keepdims
  buf := Storage.ofFn (blockOuter a.shape p) fun o =>
    Storage.argRange better stop a.buf (o * blockMid a.shape p c) (blockMid a.shape p c) (by
      have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c) o.2
      rw [a.size_buf, size_eq_block a.shape p c, h1, Nat.mul_one]
      exact this) hn
  size_buf := by
    rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1, Nat.mul_one]

/-- The reduction with `argBestList better` along the axes `p ≤ k < p + c` (`hb`), followed by axes
of `inner` entries: the fiber of the output entry `o * inner + i` is the entry `i` of the `n`
slices of block `o`, at the positions `(o * n + r) * inner + i` of the buffer of `a`, scanned in
place by `Storage.argStride`. -/
@[specialize] def reduceArgStride (better : α → α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (hn : 0 < blockMid a.shape p c) : NDArray Nat where
  shape := reduceShape m a.shape keepdims
  buf := Storage.ofFn2 (blockOuter a.shape p) (blockInner a.shape p c)
    (fun o ho => (⟨o * blockMid a.shape p c * blockInner a.shape p c, by
      have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c * blockInner a.shape p c) ho
      rw [a.size_buf, size_eq_block a.shape p c, Nat.mul_assoc, Nat.mul_assoc]
      exact this⟩ :
        {x : Nat // x + blockMid a.shape p c * blockInner a.shape p c ≤ Storage.size a.buf}))
    fun x i hi => Storage.argStride better a.buf (x.1 + i) (blockInner a.shape p c)
      (blockMid a.shape p c) (by
        obtain ⟨xv, hx⟩ := x
        dsimp only
        have e : (blockMid a.shape p c - 1) * blockInner a.shape p c + blockInner a.shape p c =
            blockMid a.shape p c * blockInner a.shape p c := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        generalize (blockMid a.shape p c - 1) * blockInner a.shape p c = y at e ⊢
        generalize blockMid a.shape p c * blockInner a.shape p c = z at e hx
        lia) (by lia)
  size_buf := by
    rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn,
      size_reduceShape_block hm hb keepdims]

/-- The code of `reduceArgBestUntil?`: the fibers are scanned in place in the buffer of `a`, where
they are contiguous when the reduced axes are the last ones (`reduceArgBlock`, which stops at an
entry `x` with `stop x`), and otherwise read with a step (`reduceArgStride`). -/
@[specialize] def reduceArgBestUntilImpl? (better : α → α → Bool) (stop : α → Bool)
    (_hstop : ∀ x y, stop x = true → better y x = false) (a : NDArray α) (axis : Option Int := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  match h : argAxisMask a.ndim axis with
  | none => none
  | some m =>
    if hz : (reducedShape m a.shape).size = 0 then none
    else
      let pc := maskBlock m
      if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
        have hn : 0 < blockMid a.shape pc.1 pc.2 := by
          have hl := le_length_of_eq_blockMask hb
          have hm' : m.length = a.shape.length := length_argAxisMask h
          have : reducedShape m a.shape = (a.shape.drop pc.1).take pc.2 := by
            rw [hb]; exact reducedShape_blockMask (by lia)
          rw [this] at hz
          exact Nat.pos_of_ne_zero hz
        if h1 : blockInner a.shape pc.1 pc.2 = 1 then
          some (a.reduceArgBlock better stop m (length_argAxisMask h) keepdims pc.1 pc.2 hb h1 hn)
        else some (a.reduceArgStride better m (length_argAxisMask h) keepdims pc.1 pc.2 hb hn)
      else some (a.reduce (argBestList better ·.toList) m (length_argAxisMask h) keepdims)

/-- The code of `reduceArgBest?`: `reduceArgBestUntilImpl?`, without stopping early. -/
@[specialize] def reduceArgBestImpl? (better : α → α → Bool) (a : NDArray α) (axis : Option Int := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  a.reduceArgBestUntilImpl? better (fun _ => false) (fun _ _ h => by simp at h) axis keepdims

end ArgMaxMin

section Mean

variable [FloatOps α] [Add α] [Div α] [Zero α] [PairwiseSumOps α]

/-- The code of `meanMask`: the sums of the fibers in NumPy's order (`reduceRuns`), each divided by
the number of entries of a fiber, in place. -/
@[specialize] def meanMaskImpl (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) : NDArray α :=
  (a.reduceRuns id none m hm keepdims).mapInPlaceImpl
    (· / FloatOps.ofNat (reducedShape m a.shape).size)

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [PairwiseSumOps α] [LT α]
  [DecidableLT α] [BEq α]

omit [PairwiseSumOps α] in
/-- The means of the fibers along the block of axes `p ≤ k < p + c` (`hb`), added one by one: their
sums (`reduceBlockWith`), each divided by the number of entries of a fiber. This is NumPy's order
when the block is followed by an axis of length other than `1`. -/
@[specialize] def meanBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) : NDArray α :=
  (a.reduceBlockWith m hm keepdims p c hb 0 (blockMid a.shape p c) (by lia)
    (Storage.ofFn _ fun _ => 0) (Storage.size_ofFn _ _) fun _ _ acc x => acc + x).mapInPlaceImpl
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
  (a.reduceRunsBlock id none m hm keepdims p c hb h1).mapInPlaceImpl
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
computed once by `meanRunsBlock`, then the sums of the squared deviations by
`Storage.sumRunsRange`. -/
@[specialize] def varRunsBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (corr : α) : NDArray α :=
  let μ := a.meanRunsBlock m hm keepdims p c hb h1
  have hμ : Storage.size μ.buf = blockOuter a.shape p := size_buf_meanRunsBlock a m hm keepdims p c hb h1
  { shape := reduceShape m a.shape keepdims
    buf := Storage.ofFn (blockOuter a.shape p) fun o =>
      let y := Storage.get μ.buf o (by rw [hμ]; exact o.2)
      Storage.sumRunsRange (blockMid a.shape p c) (blockMid a.shape p c)
          (fun x => (x - y) * (x - y)) a.buf (o * blockMid a.shape p c) (blockMid a.shape p c) (by
            have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c) o.2
            rw [a.size_buf, size_eq_block a.shape p c, h1, Nat.mul_one]
            exact this) /
        Scalar.maximum (FloatOps.ofNat (blockMid a.shape p c) - corr) 0
    size_buf := by
      rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1, Nat.mul_one] }

/-- The code of `varMask`. When the reduced axes are consecutive, the fibers are not built: followed by axes of length `1` only, the fibers are contiguous (`varRunsBlock`);
otherwise the means are computed by `meanBlock`, then the sums of the squared deviations
(`reduceBlockWith`), adding the entries one by one as NumPy does then. -/
@[specialize] def varMaskImpl (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (c : α)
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
          acc + (x - y) * (x - y)).mapInPlaceImpl
        (· / Scalar.maximum (FloatOps.ofNat (blockMid a.shape pc.1 pc.2) - c) 0)
  else a.reduce (varAll (runLength m a.shape) · c) m hm keepdims

end Var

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

/-- The code of `cumulative`. The entries of `a` form `outer` blocks of `L = a.shape[k]` rows of `inner` entries, and the lines
along `k` are the columns of the blocks. The columns are scanned in place (`Storage.scanBlock`), in
the buffer of `a` (copied if it is shared), or, with `includeInitial`, in a copy with a row of
`init` at the start of each block. -/
@[specialize] def cumulativeImpl (f : α → α → α) (init : α) (a : NDArray α) (k : Nat) (hk : k < a.ndim)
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

end NDArray

end Numeric
