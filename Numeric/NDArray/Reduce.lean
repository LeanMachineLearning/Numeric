/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Fiber
public import Numeric.Spec.NDArray.Fiber
public import Numeric.ForLean.Nat
public import Numeric.Pairwise
public import Numeric.NDArray.Manipulation
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Fiber

/-!
# Reductions

A reduction reduces the entries of an array along some of its axes. The reduced axes are given by a
mask: a list of booleans with one entry per axis, `true` for the reduced axes.

For an output multi-index `j`, the *fiber* of `j` is the array of the entries of `a` whose kept
coordinates are `j`, indexed by their reduced coordinates. The entry of `reduce φ a m` at `j` is `φ` of the fiber of
`j` (`getElem_reduce`). The order of evaluation is part of the specification, since for floating
point numbers it determines the result: `prod` folds the fiber in row-major order from `1`. The sums
follow NumPy's order (`Numeric.NDArray.Sum`): the runs of `runLength m a.shape` consecutive entries
of the fiber, along the last reduced axes, are summed pairwise.

`prod`, `max`, `min`, `all` and `any` are reductions, with the array API's arguments `axis` and
`keepdims`.

## Computation

Folds over the fibers (`reduceFold`, `reduceFoldFirst`) do not build the fibers. When the reduced
axes are consecutive (`blockMask`), the entries of `a` form `outer` blocks of `n` slices of `inner`
entries, and `Storage.reduceBlock` computes the result in place in an output buffer, reading the
buffer of `a` in order: along the last axes (`inner = 1`) each fiber is contiguous and folded by a
`USize` loop over its positions (`Storage.foldRange`); otherwise the slices of a block are added to
the block of the output four at a time (`Storage.accumRow4`), then one at a time
(`Storage.accumRow`). Every output entry sees the same operations, in the same order, as the fold
of its fiber (`toArray_reduceBlock`, `getElem_reduceBlockWith`). Other masks fold each fiber with
`foldAffine`. The kernel of the sums, `reduceRuns`, sums the contiguous fibers of a block of trailing
axes with `Storage.sumRunsRange`, adds the slices one by one along other blocks
(`reduceBlockWith`), and gathers the fibers of other masks.
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- Reduces the axes of `a` where the mask `m` is `true`: the entry at `j` is `φ` of the fiber of
`j`. With `keepdims`, the reduced axes stay, with length `1`. -/
@[expose, specialize] def reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then
    -- Fast path: when all axes are reduced, the only fiber is `a` itself.
    scalar (φ a)
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj))

/-- The array API's reductions: reduces with `φ` the axes `axis` (all of them if `none`), with
`keepdims`. Panics if an axis is out of range or repeated. -/
@[specialize] def reduceAxes (φ : NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduce φ m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- `reduce` with a left fold of `op` from `init` over each fiber, computed without building the
fibers (`reduceFold_eq`). When the reduced axes are consecutive, the buffer of `a` is read in order
(`reduceBlockWith`). -/
@[specialize] def reduceFold (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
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

/-- `reduce` with `foldFirst f init` on each fiber: each fiber is folded with `f` from its first
entry, or is `init` if it is empty (`reduceFoldFirst_eq`). When the reduced axes are consecutive,
the fibers are not built and the buffer of `a` is read in order (`reduceBlockWith`). -/
@[specialize] def reduceFoldFirst (f : α → α → α) (init : α) (a : NDArray α) (m : List Bool)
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
    else a.reduce (·.foldFirst f init) m hm keepdims

/-- `reduceAxes` with a left fold of `op` from `init`, computed without building the fibers. -/
@[specialize] def reduceAxesFold (op : β → α → β) (init : β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceFold op init m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The product of the entries along the axes `axis` (all of them if `none`): each fiber is
multiplied from `1`, in row-major order (`prod_eq_reduceAxes`). -/
@[specialize] def prod [Mul α] [One α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxesFold (· * ·) 1 axis keepdims

/-! ### Sums and products in another type

NumPy's `sum` and `prod` take a `dtype` argument: the type of the result, in which the entries are
accumulated. Each entry is converted to it, then added (multiplied) to the running value. By
default NumPy accumulates booleans and the signed integer types of at most 32 bits in `int64`, and
the unsigned ones in `uint64`, so that their sums do not wrap around as quickly (`Numeric.AnyReduce`).
The sums with a conversion are `NDArray.sumMap` (`Numeric.NDArray.Sum`). -/

/-- `reduceFold` along the axes `axis` (all of them if `none`) of the entries converted by `f`: each
fiber is folded with `op` from `init`, each entry being converted by `f` before it is combined. Returns
`none` if an axis is out of range or repeated. -/
@[specialize] def reduceAxesFoldMap? (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.reduceFold (fun acc x => op acc (f x)) init m (length_axisMask h) keepdims)
  | none => none

/-- The product of the entries converted by `f`, along the axes `axis` (all of them if `none`):
each fiber is multiplied from `1`, in row-major order, after converting each entry by `f`
(`prodMap_eq_prod_map`, `prodMap_eq_reduceAxes`). This is NumPy's `prod` with `dtype`, where `f`
is the cast to the `dtype`. Panics if an axis is out of range or repeated. -/
@[specialize] def prodMap [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.reduceAxesFold (fun acc x => acc * f x) 1 axis keepdims

/-- `prodMap`, or `none` if an axis is out of range or repeated. -/
@[specialize] def prodMap? [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.reduceAxesFoldMap? (· * ·) 1 f axis keepdims

/-- Whether all entries along the axes `axis` (all of them if `none`) are true: each fiber is
folded with `&&` from `true` (`all_eq_reduceAxes`). -/
def all (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxesFold (· && ·) true axis keepdims

/-- Whether some entry along the axes `axis` (all of them if `none`) is true: each fiber is folded
with `||` from `false` (`any_eq_reduceAxes`). -/
def any (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxesFold (· || ·) false axis keepdims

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