/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Pairwise
public import Numeric.NDArray.Fiber
public import Numeric.Properties.NDArray.Fiber
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Fiber
import all Numeric.NDArray.Manipulation

/-!
# Reductions

A reduction reduces the entries of an array along some of its axes. The reduced axes are given by a
mask: a list of booleans with one entry per axis, `true` for the reduced axes
(`Numeric.NDArray.Fiber`).

For an output multi-index `j`, the *fiber* of `j` is the array of the entries of `a` whose kept
coordinates are `j`, indexed by their reduced coordinates. The entry of `reduce φ a m` at `j` is `φ`
of the fiber of `j` (`getElem_reduce`). The order of evaluation is part of the specification, since
for floating point numbers it determines the result: `reduceFold` folds the entries of each fiber in
row-major order, and `reduceFoldFirst` folds them from the first one (`foldFirstList`). The sums
follow NumPy's order (`Numeric.NDArray.Sum`): the runs of `runLength m a.shape` consecutive entries
of the fiber, along the last reduced axes, are summed pairwise.

`prod`, `all` and `any` are reductions, with the array API's arguments `axis` and `keepdims`.

## Computation

`reduce`, `reduceFold` and `reduceFoldFirst` are specifications, with the fibers as lists. Their
code, `reduceImpl`, `reduceFoldImpl` and `reduceFoldFirstImpl`, does not build the fibers when it
can, and the `@[csimp]` theorems substitute it in compiled code. When the reduced axes are
consecutive (`blockMask`), the folds run over the buffer of `a` in order, in place in an output
buffer (`reduceBlockWith`, with `Storage.reduceBlock` of `Numeric.Storage.Reduce`): every output
entry sees the same operations, in the same order, as the fold of its fiber
(`getElem_reduceBlockWith`). Other masks fold each fiber where it lies in the buffer of `a`
(`foldAffine`). The kernel of the sums, `reduceRuns`, sums the contiguous fibers of a block of
trailing axes with `Storage.sumRunsRange`, adds the slices one by one along other blocks
(`reduceBlockWith`), and gathers the fibers of other masks.
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-! ### Specifications and their code -/

/-- Reduces the axes of `a` where the mask `m` is `true`: the entry at `j` is `φ` of the fiber of
`j`. With `keepdims`, the reduced axes stay, with length `1`. This is the specification; the code
is `reduceImpl` (`reduce_eq_reduceImpl`). -/
@[expose] noncomputable def reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  ofFn (reduceShape m a.shape keepdims) fun j hj =>
    φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj))

/-- The code of `reduce`: when all the axes are reduced, without `keepdims`, the only fiber is `a`
itself, which is not copied. -/
@[specialize] def reduceImpl (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then scalar (φ a)
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj))

/-- The code of `reduce` computes `reduce`. -/
@[csimp] theorem reduce_eq_reduceImpl : @reduce = @reduceImpl := by
  funext α β _ _ φ a m hm keepdims
  unfold reduce reduceImpl
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have hs : reduceShape m a.shape keepdims = [] := by
      simp [reduceShape, h.2, keptShape_all_true h.1]
    apply NDArray.ext (by simp only [shape_ofFn, hs, shape_scalar])
    intro j hj _
    have hk : reduceKept m keepdims j = [] := by
      have := (inBounds_reduceKept (s := a.shape) (show InBounds j (reduceShape m a.shape keepdims)
        from hj)).length_eq
      rw [keptShape_all_true h.1] at this
      exact List.eq_nil_of_length_eq_zero this
    rw [getElem_ofFn, getElem_scalar, fiber_congr a m hm hk, fiber_all_true a m hm h.1]
  · rfl

/-- `reduce` with a left fold of `op` from `init` over the entries of each fiber, in row-major
order. This is the specification; the code is `reduceFoldImpl` (`reduceFold_eq_reduceFoldImpl`). -/
@[expose] noncomputable def reduceFold (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  a.reduce (fun x => x.toList.foldl op init) m hm keepdims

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

/-- `reduceFoldImpl` folds each fiber. -/
theorem reduceFoldImpl_eq (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFoldImpl op init m hm keepdims = a.reduce (·.foldl op init) m hm keepdims := by
  unfold reduceFoldImpl
  split
  · rename_i h
    rw [reduce_eq_reduceImpl]
    unfold reduceImpl
    simp only [h, ↓reduceIte]
  · rename_i h
    dsimp only
    split
    · rename_i hb
      apply NDArray.ext (by simp [reduce])
      intro j h1 h2
      rw [getElem_reduceBlockWith]
      simp only [reduce, getElem_ofFn]
      rw [foldl_eq, Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _)]
      simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
    · unfold reduce
      congr 1
      funext j hj
      rw [foldAffine_eq, fiber_eq_fiberImpl]
      rfl

/-- The code of `reduceFold` computes `reduceFold`. -/
@[csimp] theorem reduceFold_eq_reduceFoldImpl : @reduceFold = @reduceFoldImpl := by
  funext α β _ _ op init a m hm keepdims
  rw [reduceFoldImpl_eq]
  unfold reduceFold
  simp only [foldl_eq, toList, Array.foldl_toList]

/-- `reduce` with `foldFirstList f init` on the entries of each fiber: each fiber is folded with
`f` from its first entry, in row-major order, or is `init` if it is empty. This is the
specification; the code is `reduceFoldFirstImpl` (`reduceFoldFirst_eq_reduceFoldFirstImpl`). -/
@[expose] noncomputable def reduceFoldFirst (f : α → α → α) (init : α) (a : NDArray α)
    (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray α :=
  a.reduce (fun x => foldFirstList f init x.toList) m hm keepdims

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
    else a.reduce (·.foldFirst f init) m hm keepdims

/-- `reduceFoldFirstImpl` folds each fiber from its first entry. -/
theorem reduceFoldFirstImpl_eq (f : α → α → α) (init : α) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFoldFirstImpl f init m hm keepdims = a.reduce (·.foldFirst f init) m hm keepdims := by
  unfold reduceFoldFirstImpl
  split
  · rename_i h
    rw [reduce_eq_reduceImpl]
    unfold reduceImpl
    simp only [h, ↓reduceIte]
  · rename_i h
    dsimp only
    split
    · rename_i hb
      split
      · rename_i hn
        apply NDArray.ext (by simp [reduce])
        intro j h1 h2
        have hj' : InBounds j (reduceShape m a.shape keepdims) := by simpa using h1
        obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj'
        rw [getElem_reduceBlockWith]
        simp only [reduce, getElem_ofFn]
        rw [foldFirst_eq_fold _ _ _ (blockMid a.shape (maskBlock m).1 (maskBlock m).2 - 1) ?_]
        rotate_left
        · rw [size_toArray_fiber_block hm hb]; lia
        simp only [Nat.add_comm 1]
        congr 1
        simp only [firstSlices, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
        rw [getElem_toArray_fiber_block a m hm hb]
        simp only [toArray, hdiv, hmod, Nat.add_zero]
      · rename_i hn
        apply NDArray.ext (by simp [reduce])
        intro j h1 h2
        rw [getElem_reduceBlockWith]
        simp only [reduce, getElem_ofFn]
        rw [foldFirst_eq]
        have he : (a.fiber m hm (reduceKept m keepdims j)
            (inBounds_reduceKept (by simpa using h1))).toList = [] := by
          apply List.eq_nil_of_length_eq_zero
          rw [toList, Array.length_toList, size_toArray_fiber_block hm hb]
          lia
        rw [he]
        simp only [Nat.fold_zero, Storage.toArray_ofFn, Array.getElem_ofFn]
    · rfl

/-- The code of `reduceFoldFirst` computes `reduceFoldFirst`. -/
@[csimp] theorem reduceFoldFirst_eq_reduceFoldFirstImpl :
    @reduceFoldFirst = @reduceFoldFirstImpl := by
  funext α _ f init a m hm keepdims
  rw [reduceFoldFirstImpl_eq]
  unfold reduceFoldFirst
  simp only [foldFirst_eq_foldFirstList]

/-! ### Callers -/

/-- The array API's reductions: reduces with `φ` the axes `axis` (all of them if `none`), with
`keepdims`. Panics if an axis is out of range or repeated. -/
@[expose, specialize] def reduceAxes (φ : NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduce φ m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- `reduceAxes` with a left fold of `op` from `init`, computed without building the fibers. -/
@[expose, specialize] def reduceAxesFold (op : β → α → β) (init : β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceFold op init m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The product of the entries along the axes `axis` (all of them if `none`): each fiber is
multiplied from `1`, in row-major order (`prod_eq_reduceAxes`). -/
@[expose, specialize] def prod [Mul α] [One α] (a : NDArray α) (axis : Option (List Int) := none)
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
@[expose, specialize] def reduceAxesFoldMap? (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.reduceFold (fun acc x => op acc (f x)) init m (length_axisMask h) keepdims)
  | none => none

/-- The product of the entries converted by `f`, along the axes `axis` (all of them if `none`):
each fiber is multiplied from `1`, in row-major order, after converting each entry by `f`
(`prodMap_eq_prod_map`, `prodMap_eq_reduceAxes`). This is NumPy's `prod` with `dtype`, where `f`
is the cast to the `dtype`. Panics if an axis is out of range or repeated. -/
@[expose, specialize] def prodMap [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.reduceAxesFold (fun acc x => acc * f x) 1 axis keepdims

/-- `prodMap`, or `none` if an axis is out of range or repeated. -/
@[expose, specialize] def prodMap? [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.reduceAxesFoldMap? (· * ·) 1 f axis keepdims

/-- Whether all entries along the axes `axis` (all of them if `none`) are true: each fiber is
folded with `&&` from `true` (`all_eq_reduceAxes`). -/
@[expose] def all (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxesFold (· && ·) true axis keepdims

/-- Whether some entry along the axes `axis` (all of them if `none`) is true: each fiber is folded
with `||` from `false` (`any_eq_reduceAxes`). -/
@[expose] def any (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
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