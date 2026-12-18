/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Pairwise
public import Numeric.NDArray.Fiber

/-!
# The code of the reductions

`reduceImpl`, `reduceFoldImpl` and `reduceFoldFirstImpl` compute `NDArray.reduce`,
`NDArray.reduceFold` and `NDArray.reduceFoldFirst` (`Numeric.NDArray.Reduce`, where the `@[csimp]`
theorems substitute them). They do not build the fibers when they can: when the reduced axes are
consecutive (`blockMask`), the folds run over the buffer of `a` in order, in place in an output
buffer (`reduceBlockWith`, with `Storage.reduceBlock` of `Numeric.Storage.Reduce`); other masks
fold each fiber where it lies in the buffer of `a` (`foldAffine`).

The kernel of the sums, `reduceRuns`, sums the contiguous fibers of a block of trailing axes with
`Storage.sumRunsRange` (`reduceRunsBlock`), adds the slices one by one along other blocks
(`reduceBlockWith`), and gathers the fibers of other masks. Its properties are in
`Numeric.Properties.NDArray.Reduce` (`reduceRuns_eq`).
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The code of `reduce`: when all the axes are reduced, without `keepdims`, the only fiber is `a`
itself, which is not copied. -/
@[specialize] def reduceImpl (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then scalar (φ a)
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj))

/-- The code of `reduceFold`, which does not build the fibers: when the reduced axes are
consecutive, the buffer of `a` is read in order (`reduceBlockWith`); otherwise each fiber is
folded where it lies in the buffer of `a` (`foldAffine`). -/
@[specialize] def reduceFoldImpl (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then scalar (a.foldl op init)
  else
    let pc := maskBlock m
    if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
      a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 (blockMid a.shape pc.1 pc.2) (by lia)
        (Storage.ofFn _ fun _ => init) (Storage.size_ofFn _ _) fun _ _ acc x => op acc x
    else
      ofFn (reduceShape m a.shape keepdims) fun j hj =>
        a.foldAffine (reducedShape m a.shape)
          (dot (reduceKept m keepdims j) (keptStrides m (cstrides a.shape)))
          (reducedStrides m (cstrides a.shape)) (length_reducedStrides hm (length_cstrides _))
          (fiber_affineValid a m hm _ (inBounds_reduceKept hj)) op init

/-- The code of `reduceFoldFirst`: when the reduced axes are consecutive, the fibers are not built
and the buffer of `a` is read in order (`reduceBlockWith`), from the first slice of each block
(`firstSlices`). -/
@[specialize] def reduceFoldFirstImpl (f : α → α → α) (init : α) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray α :=
  if m.all id && !keepdims then scalar (a.foldFirst f init)
  else
    let pc := maskBlock m
    if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
      if hn : 0 < blockMid a.shape pc.1 pc.2 then
        a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 1 (blockMid a.shape pc.1 pc.2 - 1) (by lia)
          (a.firstSlices pc.1 pc.2 hn) (size_firstSlices a _ _ hn) fun _ _ acc x => f acc x
      else
        a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 0 (by lia)
          (Storage.ofFn _ fun _ => init) (Storage.size_ofFn _ _) fun _ _ acc x => f acc x
    else a.reduceImpl (·.foldFirst f init) m hm keepdims

/-- `reduceFoldFirstImpl`, given a test `skip acc x` that `f acc x = acc` and a test `stop acc` that
`f acc x = acc` for every `x` (`reduceFoldFirstUntilImpl_eq`): along contiguous fibers (all the
axes, or a block of axes followed by axes of length `1` only) of at least `64` entries, each fiber
is folded by `Storage.foldFirstUntilRange`, which skips the runs of entries that leave the running
value unchanged and stops once `stop` holds. Shorter fibers, and the other reductions, are those of
`reduceFoldFirstImpl`: on a few entries, the skipping costs more than it saves. -/
@[specialize] def reduceFoldFirstUntilImpl (f : α → α → α) (skip : α → α → Bool)
    (stop : α → Bool) (init : α) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool := false) : NDArray α :=
  if m.all id && !keepdims then
    scalar (Storage.foldFirstUntilRange f skip stop init a.buf 0 (Storage.size a.buf) (by lia))
  else
    let pc := maskBlock m
    if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
      if h1 : blockInner a.shape pc.1 pc.2 = 1 ∧ 64 ≤ blockMid a.shape pc.1 pc.2 then
        { shape := reduceShape m a.shape keepdims
          buf := Storage.ofFn (blockOuter a.shape pc.1) fun o =>
            Storage.foldFirstUntilRange f skip stop init a.buf (o * blockMid a.shape pc.1 pc.2)
              (blockMid a.shape pc.1 pc.2) (by
                have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape pc.1 pc.2) o.2
                rw [a.size_buf, size_eq_block a.shape pc.1 pc.2, h1.1, Nat.mul_one]
                exact this)
          size_buf := by
            rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1.1, Nat.mul_one] }
      else a.reduceFoldFirstImpl f init m hm keepdims
    else a.reduceFoldFirstImpl f init m hm keepdims

/-! ### Kernels of the sums

The code of the sums of `Numeric.NDArray.Sum` reduces with `reduceRuns`, which does not build the
fibers when the reduced axes are consecutive. -/

/-- The reduction of `a` along the block of axes `p ≤ k < p + c`, followed by axes of length `1`
only (`blockInner = 1`): the fiber of the output entry `o` is the contiguous range of the entries
`o * n, …, o * n + n - 1` of `a`, where `n = blockMid a.shape p c`, summed by
`Storage.sumRunsRange` after converting its entries by `f`. -/
@[specialize] def reduceRunsBlock [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (B : Option Nat)
    (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat)
    (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1) : NDArray β where
  shape := reduceShape m a.shape keepdims
  buf := Storage.ofFn (blockOuter a.shape p) fun o =>
    Storage.sumRunsRange (blockMid a.shape p c) (B.getD (blockMid a.shape p c)) f a.buf
      (o * blockMid a.shape p c) (blockMid a.shape p c) (by
        have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c) o.2
        rw [a.size_buf, size_eq_block a.shape p c, h1, Nat.mul_one]
        exact this)
  size_buf := by
    rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1, Nat.mul_one]

/-- `reduce` with `sumRuns L (B.getD L)` of the entries of each fiber converted by `f`, where
`L = runLength m a.shape` (`reduceRuns_eq`): `B` is the size of NumPy's buffer, `none` without a
cast. When the reduced axes are consecutive, the fibers are not built: followed by axes of length
`1` only, each fiber is a contiguous range of the buffer of `a` (`reduceRunsBlock`); followed by
other axes, `L = 1` and the slices are added one by one to the output (`reduceBlockWith`).
Otherwise each fiber is gathered, then summed by `Storage.sumRunsRange`. -/
@[specialize] def reduceRuns [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (B : Option Nat)
    (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) : NDArray β :=
  let pc := maskBlock m
  if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
    if h1 : blockInner a.shape pc.1 pc.2 = 1 then
      a.reduceRunsBlock f B m hm keepdims pc.1 pc.2 hb h1
    else
      a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 (blockMid a.shape pc.1 pc.2) (by lia)
        (Storage.ofFn _ fun _ => 0) (Storage.size_ofFn _ _) fun _ _ acc x => acc + f x
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      Storage.sumRunsRange (runLength m a.shape) (B.getD (runLength m a.shape)) f
        (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).buf 0
        (Storage.size (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).buf)
        (by lia)

end NDArray

end Numeric
