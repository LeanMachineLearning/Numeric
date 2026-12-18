/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Statistics.Defs
public import Numeric.NDArray.Statistics.Impl
public import Numeric.Properties.NDArray.Statistics.Impl
public import Numeric.NDArray.Reduce
public import Numeric.Properties.NDArray.Reduce
public import Numeric.NDArray.Scan
public import Numeric.Properties.NDArray.Scan
public import Numeric.NDArray.Elementwise
public import Numeric.Properties.NDArray.Elementwise
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Elementwise
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Scan
import all Numeric.NDArray.Statistics.Impl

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

`mapInPlace`, `max?`, `min?`, `reduceFoldFirstUntil?`, `meanMask`, `varMask`, `reduceArgBest?`,
`reduceArgBestUntil?` and `cumulative` are specifications, as reductions of the fibers
(`NDArray.reduce`) and folds of the lines (`NDArray.line`). Their code is in the twins
`mapInPlaceImpl`, `maxImpl?`, `minImpl?`, `reduceFoldFirstUntilImpl?`, `meanMaskImpl`,
`varMaskImpl`, `reduceArgBestImpl?`, `reduceArgBestUntilImpl?` and `cumulativeImpl` of
`Numeric.NDArray.Statistics.Impl`, which the `@[csimp]` theorems substitute in compiled code, from
the theorems of `Numeric.Properties.NDArray.Statistics.Impl`. `max` and `min` fold the contiguous
fibers of at least `64` entries with `reduceFoldFirstUntilImpl` (`Storage.foldFirstUntilRange`),
which looks for the next entry above the running maximum four entries at a time, and stops at a
NaN; along other axes, and on shorter fibers, they use the kernels of `reduceFoldFirst`. `reduceFoldFirstUntil?` and `reduceArgBestUntil?` also stop
once the result is known (`true` for the maximum of booleans), as NumPy does. `mean` and `var` use
the kernels of the sums when the reduced axes are consecutive (`reduceRuns`, `reduceBlockWith`,
`Storage.sumRunsRange`), with the divisions made in place. `argmax` and `argmin` scan the fibers in
place: with `Storage.argRange` when the reduced axes are the last ones, so that the fibers are
contiguous, looking for the next better entry four entries at a time, and with
`Storage.argStride` otherwise, reading every `inner`-th entry. The cumulative
folds scan the columns of the blocks of rows in place (`Storage.scanBlock`), keeping the running
value in a register along a contiguous axis (`Storage.scanLoop`).
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### Folds of lists -/

section Lists

variable {α : Type u}

/-- The folds of the prefixes of a list, from the shortest: the entry at `i` is
`foldFirstList f init (l.take i)` (`getElem_scanFirst`). -/
@[expose] def scanFirst (f : α → α → α) (init : α) : List α → List α
  | [] => [init]
  | x :: xs => init :: xs.scanl f x

@[simp] theorem length_scanFirst (f : α → α → α) (init : α) (l : List α) :
    (scanFirst f init l).length = l.length + 1 := by
  cases l <;> simp [scanFirst]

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

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- Reduces with `φ` the axes `axis` (all of them if `none`), like `reduceAxes`, but returns `none`
if an axis is out of range or repeated, or if the fibers are empty: NumPy's reductions without
identity (`maximum`, `argmax`, …) raise then. -/
@[expose, specialize] def reduceNonempty? (φ : NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduce φ m (length_axisMask h) keepdims)

/-- Applies `f` to every entry: `a.map f`. This is the specification; the code is
`mapInPlaceImpl` (`mapInPlace_eq_mapInPlaceImpl`), which writes in place when the buffer of `a` is
not shared. -/
@[expose] noncomputable def mapInPlace (f : α → α) (a : NDArray α) : NDArray α := a.map f

/-- The code of `mapInPlace` computes `mapInPlace`. -/
@[csimp] theorem mapInPlace_eq_mapInPlaceImpl : @mapInPlace = @mapInPlaceImpl := by
  funext α _ f a
  apply NDArray.ext (by simp [mapInPlace, mapInPlaceImpl])
  intro j h1 h2
  simp only [mapInPlace, getElem_map]
  show f (Storage.get _ _ _) = Storage.get _ _ _
  simp [mapInPlaceImpl]

@[simp] theorem shape_mapInPlace (f : α → α) (a : NDArray α) : (a.mapInPlace f).shape = a.shape := by
  rfl

@[simp] theorem getElem_mapInPlace (f : α → α) (a : NDArray α) (j : List Nat)
    (hj : InBounds j (a.mapInPlace f).shape) : (a.mapInPlace f)[j] = f (a[j]'(by simpa using hj)) := by
  simp only [mapInPlace, getElem_map]
  rfl

/-- Folds each fiber along the axes `axis` (all of them if `none`) with `f` from its first entry, like
`reduceNonempty? (·.foldFirst f init)`, without building the fibers (`reduceFoldFirst`). Returns
`none` if an axis is out of range or repeated, or if the fibers are empty. -/
@[expose, specialize] def reduceFoldFirstNonempty? (f : α → α → α) (init : α) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  match h : axisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduceFoldFirst f init m (length_axisMask h) keepdims)

/-- `reduceFoldFirstNonempty? f init`, given a test `skip acc x` that `f acc x = acc` and a test
`stop acc` that `f acc x = acc` for every `x`: its code, `reduceFoldFirstUntilImpl?`
(`reduceFoldFirstUntil?_eq_reduceFoldFirstUntilImpl?`), skips the runs of entries `x` with
`skip acc x` and stops folding a fiber once `stop acc`. With `Scalar.maximum` on booleans, `stop`
can be `id`: the maximum of the fiber is `true` from its first `true` entry on, so that NumPy's
`max` of booleans stops there. -/
@[expose] noncomputable def reduceFoldFirstUntil? (f : α → α → α) (skip : α → α → Bool)
    (stop : α → Bool) (_hskip : ∀ acc x, skip acc x = true → f acc x = acc)
    (_hstop : ∀ acc x, stop acc = true → f acc x = acc) (init : α) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? f init axis keepdims

/-- The code of `reduceFoldFirstUntil?` computes `reduceFoldFirstUntil?`. -/
@[csimp] theorem reduceFoldFirstUntil?_eq_reduceFoldFirstUntilImpl? :
    @reduceFoldFirstUntil? = @reduceFoldFirstUntilImpl? := by
  funext α _ f skip stop hskip hstop init a axis keepdims
  unfold reduceFoldFirstUntil? reduceFoldFirstNonempty? reduceFoldFirstUntilImpl?
  split
  · rename_i h
    split
    · rfl
    · rename_i h'
      rw [h] at h'
      cases h'
  · rename_i m h
    by_cases hz : (reducedShape m a.shape).size = 0
    · simp only [hz, ↓reduceIte]
      split
      · rfl
      · rename_i m' h'
        rw [h] at h'
        cases h'
        simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte]
      split
      · rename_i h'
        rw [h] at h'
        cases h'
      · rename_i m' h'
        rw [h] at h'
        cases h'
        simp only [hz, ↓reduceIte]
        rw [reduceFoldFirstUntilImpl_eq f skip stop hskip hstop,
          reduceFoldFirst_eq_reduceFoldFirstImpl, reduceFoldFirstImpl_eq]

/-! ### Maximum and minimum -/

section MaxMin

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α]

/-- The maximum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.maximum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. This
is the specification; the code is `maxImpl?` (`max?_eq_maxImpl?`), which skips the entries below the
running maximum and stops at a NaN. -/
@[expose] noncomputable def max? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? Scalar.maximum default axis keepdims

/-- The code of `max?` computes `max?`. -/
@[csimp] theorem max?_eq_maxImpl? : @max? = @maxImpl? := by
  funext α _ _ _ _ _ a axis keepdims
  unfold max? maxImpl?
  rw [← reduceFoldFirstUntil?_eq_reduceFoldFirstUntilImpl?]
  rfl

/-- The minimum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.minimum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. This
is the specification; the code is `minImpl?` (`min?_eq_minImpl?`), which skips the entries above the
running minimum and stops at a NaN. -/
@[expose] noncomputable def min? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? Scalar.minimum default axis keepdims

/-- The code of `min?` computes `min?`. -/
@[csimp] theorem min?_eq_minImpl? : @min? = @minImpl? := by
  funext α _ _ _ _ _ a axis keepdims
  unfold min? minImpl?
  rw [← reduceFoldFirstUntil?_eq_reduceFoldFirstUntilImpl?]
  rfl

/-- The maximum of the entries along the axes `axis`, as `max?`. Panics if an axis is out of range
or repeated, or if the fibers are empty. -/
@[expose] def max (a : NDArray α) (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match a.max? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axes {axis}, or empty reduction, for an array of shape {a.shape}"

/-- The minimum of the entries along the axes `axis`, as `min?`. Panics if an axis is out of range
or repeated, or if the fibers are empty. -/
@[expose] def min (a : NDArray α) (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match a.min? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axes {axis}, or empty reduction, for an array of shape {a.shape}"

end MaxMin

/-! ### Position of the maximum and of the minimum -/

/-- Reduces with `φ` along the axis `axis` (all axes, in row-major order, if `none`), as `argmax`
and `argmin` do. Returns `none` if the axis is out of range or if the fibers are empty. -/
@[expose, specialize] def reduceArg? (φ : NDArray α → Nat) (a : NDArray α) (axis : Option Int := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  match h : argAxisMask a.ndim axis with
  | none => none
  | some m =>
    if (reducedShape m a.shape).size = 0 then none
    else some (a.reduce φ m (length_argAxisMask h) keepdims)

section ArgMaxMin

variable [LT α] [DecidableLT α] [BEq α]

/-- The reduction with `argBestList better` of the entries of each fiber, along the axis `axis`
(all axes, in row-major order, if `none`): the position of the best entry, scanning from the first
one, where an entry `y` replaces the best entry `b` so far when `better y b`. Returns `none` if the
axis is out of range or if the fibers are empty. This is the specification; the code is
`reduceArgBestImpl?` (`reduceArgBest?_eq_reduceArgBestImpl?`). -/
@[expose] noncomputable def reduceArgBest? (better : α → α → Bool) (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  a.reduceArg? (fun x => argBestList better x.toList) axis keepdims

/-- `reduceArgBest? better`, given a test `stop x` that no entry is better than `x`: its code,
`reduceArgBestUntilImpl?` (`reduceArgBestUntil?_eq_reduceArgBestUntilImpl?`), stops scanning a
contiguous fiber at an entry `x` with `stop x`. With `Scalar.argmaxBetter` on booleans, `stop` can
be `id`: the position of the first `true` entry is the result, as NumPy finds it. -/
@[expose] noncomputable def reduceArgBestUntil? (better : α → α → Bool) (stop : α → Bool)
    (_hstop : ∀ x y, stop x = true → better y x = false) (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  a.reduceArgBest? better axis keepdims

/-- The code of `reduceArgBestUntil?` computes `reduceArgBestUntil?`. -/
@[csimp] theorem reduceArgBestUntil?_eq_reduceArgBestUntilImpl? :
    @reduceArgBestUntil? = @reduceArgBestUntilImpl? := by
  funext α _ better stop hstop a axis keepdims
  unfold reduceArgBestUntil? reduceArgBest? reduceArg?
  split
  · rename_i h
    unfold reduceArgBestUntilImpl?
    split
    · rfl
    · rename_i h'
      rw [h] at h'
      cases h'
  · rename_i m h
    unfold reduceArgBestUntilImpl?
    by_cases hz : (reducedShape m a.shape).size = 0
    · simp only [hz, ↓reduceIte]
      split
      · rfl
      · rename_i m' h'
        rw [h] at h'
        cases h'
        simp only [hz, ↓reduceDIte]
    · simp only [hz, ↓reduceIte]
      split
      · rename_i h'
        rw [h] at h'
        cases h'
      · rename_i m' h'
        rw [h] at h'
        cases h'
        simp only [hz, ↓reduceDIte]
        split
        · split
          · rw [reduceArgBlock_eq better stop hstop]
          · rw [reduceArgStride_eq]
        · rfl

/-- The code of `reduceArgBest?` computes `reduceArgBest?`. -/
@[csimp] theorem reduceArgBest?_eq_reduceArgBestImpl? :
    @reduceArgBest? = @reduceArgBestImpl? := by
  funext α _ better a axis keepdims
  unfold reduceArgBestImpl?
  rw [← reduceArgBestUntil?_eq_reduceArgBestUntilImpl?]
  rfl

/-- The position of the first maximum along the axis `axis`, in each fiber; with `axis = none`, the
position in the row-major order of all the entries. A NaN counts as larger than every number, so the
first NaN wins (`Scalar.argmaxBetter`). Returns `none` if the axis is out of range or if the fibers
are empty, where NumPy raises. -/
@[expose, specialize] def argmax? (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) :
    Option (NDArray Nat) :=
  a.reduceArgBest? Scalar.argmaxBetter axis keepdims

/-- The position of the first minimum along the axis `axis`, in each fiber; with `axis = none`, the
position in the row-major order of all the entries. A NaN counts as smaller than every number, so
the first NaN wins (`Scalar.argminBetter`). Returns `none` if the axis is out of range or if the
fibers are empty, where NumPy raises. -/
@[expose, specialize] def argmin? (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) :
    Option (NDArray Nat) :=
  a.reduceArgBest? Scalar.argminBetter axis keepdims

/-- The position of the first maximum along the axis `axis`, as `argmax?`. Panics if the axis is out
of range or if the fibers are empty. -/
@[expose] def argmax (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) : NDArray Nat :=
  match a.argmax? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axis {axis}, or empty sequence, for an array of shape {a.shape}"

/-- The position of the first minimum along the axis `axis`, as `argmin?`. Panics if the axis is out
of range or if the fibers are empty. -/
@[expose] def argmin (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) : NDArray Nat :=
  match a.argmin? axis keepdims with
  | some r => r
  | none => panic! s!"invalid axis {axis}, or empty sequence, for an array of shape {a.shape}"

end ArgMaxMin

/-! ### Mean, variance and standard deviation -/

section Mean

variable [FloatOps α] [Add α] [Div α] [Zero α] [PairwiseSumOps α]

/-- The mean of the entries along the axes of the mask `m`: `meanAll (runLength m a.shape)` of
each fiber, its sum in NumPy's order divided by its number of entries. This is the specification;
the code is `meanMaskImpl` (`meanMask_eq_meanMaskImpl`). -/
@[expose] noncomputable def meanMask (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) : NDArray α :=
  a.reduce (meanAll (runLength m a.shape)) m hm keepdims

/-- The code of `meanMask` computes `meanMask`. -/
@[csimp] theorem meanMask_eq_meanMaskImpl : @meanMask = @meanMaskImpl := by
  funext α _ _ _ _ _ _ a m hm keepdims
  apply NDArray.ext (by simp [meanMask, meanMaskImpl, reduceRuns_eq id (B := none) (by simp)])
  intro j h1 h2
  simp only [meanMaskImpl, ← mapInPlace_eq_mapInPlaceImpl, getElem_mapInPlace]
  rw [getElem_of_eq (reduceRuns_eq id (B := none) (by simp) ..)]
  simp only [meanMask]
  rw [getElem_reduce, getElem_reduce]
  unfold meanAll
  rw [size_eq_shape_size, shape_fiber, List.map_id]
  rfl

/-- The mean of the entries along the axes `axis` (all of them if `none`), as NumPy computes it:
`meanAll (runLength m a.shape)` of each fiber, the sum of the fiber as by `sum`, divided by its
number of entries. Panics if an axis is out of range or repeated. NumPy's `mean` of an integer array
sums it in `float64`, with a cast: converted to `float64` first, it is summed as by `sum` instead,
which differs only for runs of more than `bufferSize` entries whose sum is rounded. -/
@[expose, specialize] def mean (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.meanMask m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [PairwiseSumOps α] [LT α]
  [DecidableLT α] [BEq α]

omit [Sub α] [Mul α] [LT α] [DecidableLT α] [BEq α] in
/-- The entry of `meanBlock` at `j` is the mean of the fiber of `j`, its entries added one by one
(`meanAll 1`). -/
theorem getElem_meanBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (j : List Nat)
    (hj : InBounds j (a.meanBlock m hm keepdims p c hb).shape) :
    (a.meanBlock m hm keepdims p c hb)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by simpa [meanBlock] using hj))).meanAll 1 := by
  simp only [meanBlock, ← mapInPlace_eq_mapInPlaceImpl, getElem_mapInPlace]
  rw [getElem_reduceBlockWith]
  unfold meanAll
  simp only [sumRuns, Nat.le_refl, ↓reduceIte]
  rw [toList, Array.foldl_toList, Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _),
    size_eq_shape_size, ← size_toArray, size_toArray_fiber_block hm hb]
  simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]

omit [Sub α] [Mul α] [LT α] [DecidableLT α] [BEq α] in
/-- The entry of `meanRunsBlock` at `j` is the mean of the fiber of `j` in NumPy's order. -/
theorem getElem_meanRunsBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (j : List Nat)
    (hj : InBounds j (a.meanRunsBlock m hm keepdims p c hb h1).shape) :
    (a.meanRunsBlock m hm keepdims p c hb h1)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by simpa [meanRunsBlock] using hj))).meanAll (runLength m a.shape) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hrun := runLength_blockMask (s := a.shape) (show p + c + (m.length - p - c) =
    a.shape.length by lia)
  rw [← hb, h1] at hrun
  simp only [↓reduceIte] at hrun
  have hsz : Shape.size (reducedShape m a.shape) = blockMid a.shape p c := by
    rw [hb, reducedShape_blockMask (by lia)]; rfl
  simp only [meanRunsBlock, ← mapInPlace_eq_mapInPlaceImpl, getElem_mapInPlace]
  rw [getElem_reduceRunsBlock id (by simp)]
  unfold meanAll
  rw [size_eq_shape_size, shape_fiber, hsz]
  simp only [List.map_id, Option.getD_none]

/-- The variance of the entries along the axes of the mask `m`, with the correction `c`:
`varAll (runLength m a.shape)` of each fiber. This is the specification; the code is `varMaskImpl`
(`varMask_eq_varMaskImpl`). -/
@[expose] noncomputable def varMask (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (c : α) (keepdims : Bool) : NDArray α :=
  a.reduce (varAll (runLength m a.shape) · c) m hm keepdims

/-- `varMaskImpl` is the reduction with `varAll (runLength m a.shape)`. -/
theorem varMaskImpl_eq (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (c : α)
    (keepdims : Bool) :
    a.varMaskImpl m hm c keepdims = a.reduce (varAll (runLength m a.shape) · c) m hm keepdims := by
  have hm' : m.length = a.shape.length := hm
  unfold varMaskImpl
  dsimp only
  split
  · rename_i hb
    have hl := le_length_of_eq_blockMask hb
    have hrun := runLength_blockMask (s := a.shape) (show (maskBlock m).1 + (maskBlock m).2 +
      (m.length - (maskBlock m).1 - (maskBlock m).2) = a.shape.length by lia)
    rw [← hb] at hrun
    split
    · rename_i h1
      rw [h1] at hrun
      simp only [↓reduceIte] at hrun
      apply NDArray.ext (by simp [varRunsBlock])
      intro j h₁ h₂
      have hj : InBounds j (reduceShape m a.shape keepdims) := by simpa using h₂
      have hμ := getElem_meanRunsBlock a m hm keepdims _ _ hb h1 j hj
      rw [getElem_reduce, getElem_eq_toArray]
      simp only [varRunsBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn]
      rw [Storage.sumRunsRange_eq _ _ (fun hL => by lia)]
      have hy : Storage.get (a.meanRunsBlock m hm keepdims (maskBlock m).1 (maskBlock m).2 hb h1).buf
          (flatIndex (reduceShape m a.shape keepdims) j) (by
            rw [size_buf_meanRunsBlock]
            have := flatIndex_lt_block hm hb hj
            rw [h1, Nat.mul_one] at this
            exact this) =
          (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).meanAll
            (runLength m a.shape) := by
        have e := getElem_eq_toArray (a.meanRunsBlock m hm keepdims (maskBlock m).1 (maskBlock m).2
          hb h1) j (by simpa [meanRunsBlock] using hj)
        rw [Storage.get_eq']
        exact e.symm.trans hμ
      rw [hy, rangeList_eq_toList_fiber_block _ a m hm keepdims hb h1 j hj]
      have hsz : Shape.size (reducedShape m a.shape) =
          blockMid a.shape (maskBlock m).1 (maskBlock m).2 := by
        conv => lhs; rw [hb]
        rw [reducedShape_blockMask (by lia)]
        rfl
      unfold varAll
      simp only [size_eq_shape_size, shape_fiber, hsz, hrun]
    · rename_i h1
      simp only [h1, ↓reduceIte] at hrun
      apply NDArray.ext (by simp)
      intro j h₁ h₂
      have hj : InBounds j (reduceShape m a.shape keepdims) := by simpa using h₂
      have hμ := getElem_meanBlock a m hm keepdims _ _ hb j hj
      simp only [← mapInPlace_eq_mapInPlaceImpl]
      rw [getElem_mapInPlace, getElem_reduceBlockWith, getElem_reduce]
      unfold varAll
      simp only [hrun, ← hμ]
      simp only [sumRuns, Nat.le_refl, ↓reduceIte]
      rw [List.foldl_map, toList, Array.foldl_toList,
        Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _), size_eq_shape_size,
        ← size_toArray, size_toArray_fiber_block hm hb]
      simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
      rfl
  · rfl

/-- The code of `varMask` computes `varMask`. -/
@[csimp] theorem varMask_eq_varMaskImpl : @varMask = @varMaskImpl := by
  funext α _ _ _ _ _ _ _ _ _ _ _ a m hm c keepdims
  rw [varMaskImpl_eq]
  rfl
/-- The variance of the entries along the axes `axis` (all of them if `none`), with the correction
`correction` (NumPy's `ddof`), as NumPy computes it: `varAll (runLength m a.shape)` of each fiber.
Panics if an axis is out of range or repeated. -/
@[expose, specialize] def var (a : NDArray α) (axis : Option (List Int) := none) (correction : α := 0)
    (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.varMask m (length_axisMask h) correction keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The standard deviation of the entries along the axes `axis` (all of them if `none`), with the
correction `correction`: the square root of `var`. Panics if an axis is out of range or
repeated. -/
@[expose] def std (a : NDArray α) (axis : Option (List Int) := none) (correction : α := 0)
    (keepdims : Bool := false) : NDArray α :=
  (a.var axis correction keepdims).sqrt

end Var

/-! ### Cumulative sums and products -/

/-- The cumulative fold of `f` along the axis `k`: the shape is that of `a`, with one more entry
along `k` with `includeInitial`; the entry at `j` folds the first `j[k]` entries (`j[k] + 1`
without `includeInitial`) of the line of `a` through `j` along `k`, from the first one
(`foldFirstList`), and is `init` for an empty prefix. This is the specification; the code is
`cumulativeImpl` (`cumulative_eq_cumulativeImpl`). -/
@[expose] noncomputable def cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray α :=
  ofFn (cumulativeShape a.shape k hk includeInitial) fun j hj =>
    foldFirstList f init ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape hj)).take
      (j[k]'(lt_length_of_inBounds_set hk hj) + if includeInitial then 0 else 1))

/-- The code of `cumulative` computes `cumulative`. -/
@[csimp] theorem cumulative_eq_cumulativeImpl : @cumulative = @cumulativeImpl := by
  funext α _ f init a k hk includeInitial
  apply NDArray.ext (by rw [shape_cumulativeImpl]; rfl)
  intro j hj _
  simp only [cumulative, getElem_ofFn]
  exact (getElem_cumulativeImpl f init a k hk includeInitial j hj).symm

/-- The cumulative sum along the axis `k`: the entry at `j` is the sum of the entries of the line
through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), in order from the first
one; `0` for an empty sum. As in NumPy, the cumulative sum of `[-0.0]` is `[-0.0]`. -/
@[expose, specialize] def cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool := false) : NDArray α :=
  a.cumulative (· + ·) 0 k hk includeInitial

/-- The cumulative product along the axis `k`: the entry at `j` is the product of the entries of
the line through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), in order from the
first one; `1` for an empty product. -/
@[expose, specialize] def cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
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
@[expose] def atLeast1d (a : NDArray α) : NDArray α :=
  if h : a.ndim = 0 then a.reshape [1] (by simp [List.eq_nil_of_length_eq_zero h]) else a

/-- The cumulative fold of `f` along the axis `axis`, given as in the array API, or `none` if the
axis is invalid. A 0-dimensional array is first made 1-dimensional (`atLeast1d`), as in NumPy. -/
@[expose, specialize] def cumulative? (f : α → α → α) (init : α) (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  match cumulativeAxis? a.atLeast1d.ndim axis with
  | none => none
  | some k =>
    if hk : k < a.atLeast1d.ndim then some (a.atLeast1d.cumulative f init k hk includeInitial)
    else none

/-- The cumulative sum along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
@[expose, specialize] def cumulativeSum? [Add α] [Zero α] (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  a.cumulative? (· + ·) 0 axis includeInitial

/-- The cumulative product along the axis `axis`, given as in the array API, or `none` if the axis
is invalid (`cumulative?`). -/
@[expose, specialize] def cumulativeProd? [Mul α] [One α] (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  a.cumulative? (· * ·) 1 axis includeInitial

/-! ### Cumulative sums and products in another type -/

/-- The cumulative sum along the axis `k` of the entries converted by `f`: the cumulative sum of
`a.map f` (`getElem_cumulativeSumMap`). This is NumPy's `cumulative_sum` with `dtype`, where `f`
is the cast to the `dtype`: NumPy converts each entry, then adds it to the running sum. -/
@[expose, specialize] def cumulativeSumMap [Add β] [Zero β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray β :=
  (a.map f).cumulativeSum k hk includeInitial

/-- The cumulative product along the axis `k` of the entries converted by `f`: the cumulative
product of `a.map f` (`getElem_cumulativeProdMap`). This is NumPy's `cumulative_prod` with
`dtype`, where `f` is the cast to the `dtype`. -/
@[expose, specialize] def cumulativeProdMap [Mul β] [One β] (f : α → β) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray β :=
  (a.map f).cumulativeProd k hk includeInitial

/-- `cumulativeSumMap` along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
@[expose, specialize] def cumulativeSumMap? [Add β] [Zero β] (f : α → β) (a : NDArray α)
    (axis : Option Int := none) (includeInitial : Bool := false) : Option (NDArray β) :=
  (a.map f).cumulativeSum? axis includeInitial

/-- `cumulativeProdMap` along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
@[expose, specialize] def cumulativeProdMap? [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option Int := none) (includeInitial : Bool := false) : Option (NDArray β) :=
  (a.map f).cumulativeProd? axis includeInitial

end NDArray

end Numeric
