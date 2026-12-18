/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Reduce
public import Numeric.Properties.NDArray.Reduce
public import Numeric.NDArray.Scan
public import Numeric.Properties.NDArray.Scan
public import Numeric.NDArray.Elementwise
public import Numeric.Properties.NDArray.Elementwise
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Elementwise
import all Numeric.NDArray.Fiber.Impl
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Reduce.Impl
import all Numeric.NDArray.Scan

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

`meanMask`, `varMask`, `reduceArgBest?` and `cumulative` are specifications, as reductions of the
fibers (`NDArray.reduce`) and folds of the lines (`NDArray.line`); their code is in the twins
`meanMaskImpl`, `varMaskImpl`, `reduceArgBestImpl?` and `cumulativeImpl`, which the `@[csimp]`
theorems substitute in compiled code. `max` and `min` use the kernels of `Numeric.NDArray.Reduce`
(`reduceFoldFirst`), and `mean` and `var` those of the sums when the reduced axes are consecutive
(`reduceRuns`, `reduceBlockWith`, `Storage.sumRunsRange`), with the divisions made in place
(`mapInPlace`). `argmax` and `argmin` scan the fibers in place: with `Storage.argRange` when the
reduced axes are the last ones, so that the fibers are contiguous, and with `Storage.argStride`
otherwise, reading every `inner`-th entry. The cumulative folds scan the columns of the blocks of rows in place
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

/-- The code of `mapInPlace`: applies `f` to every entry, in place when the buffer of `a` is not
shared. -/
@[inline] def mapInPlaceImpl (f : α → α) (a : NDArray α) : NDArray α where
  shape := a.shape
  buf := Storage.mapSame f a.buf
  size_buf := by rw [Storage.size_eq, Storage.toArray_mapSame, Array.size_map, ← Storage.size_eq,
    a.size_buf]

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

/-! ### Maximum and minimum -/

section MaxMin

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α]

/-- The maximum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.maximum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. -/
@[expose, specialize] def max? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? Scalar.maximum default axis keepdims

/-- The minimum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.minimum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. -/
@[expose, specialize] def min? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceFoldFirstNonempty? Scalar.minimum default axis keepdims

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
@[expose, specialize] def reduceArg? (φ : NDArray α → Nat) (a : NDArray α) (axis : Option Int := none)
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

/-- The reduction with `argBestList better` of the entries of each fiber, along the axis `axis`
(all axes, in row-major order, if `none`): the position of the best entry, scanning from the first
one, where an entry `y` replaces the best entry `b` so far when `better y b`. Returns `none` if the
axis is out of range or if the fibers are empty. This is the specification; the code is
`reduceArgBestImpl?` (`reduceArgBest?_eq_reduceArgBestImpl?`). -/
@[expose] noncomputable def reduceArgBest? (better : α → α → Bool) (a : NDArray α)
    (axis : Option Int := none) (keepdims : Bool := false) : Option (NDArray Nat) :=
  a.reduceArg? (fun x => argBestList better x.toList) axis keepdims

/-- The code of `reduceArgBest?`: the fibers are scanned in place in the buffer of `a`, where they
are contiguous when the reduced axes are the last ones (`reduceArgBlock`), and otherwise read with
a step (`reduceArgStride`). -/
@[specialize] def reduceArgBestImpl? (better : α → α → Bool) (a : NDArray α) (axis : Option Int := none)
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
          some (a.reduceArgBlock better m (length_argAxisMask h) keepdims pc.1 pc.2 hb h1 hn)
        else some (a.reduceArgStride better m (length_argAxisMask h) keepdims pc.1 pc.2 hb hn)
      else some (a.reduce (argBestList better ·.toList) m (length_argAxisMask h) keepdims)

omit [LT α] [DecidableLT α] [BEq α] in
/-- `reduceArgBlock` is the reduction with `argBestList better`. -/
theorem reduceArgBlock_eq (better : α → α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (hn : 0 < blockMid a.shape p c) :
    a.reduceArgBlock better m hm keepdims p c hb h1 hn =
      a.reduce (argBestList better ·.toList) m hm keepdims := by
  apply NDArray.ext (by simp [reduceArgBlock])
  intro j hj1 hj2
  have hj : InBounds j (reduceShape m a.shape keepdims) := hj1
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [h1, Nat.div_one] at hdiv
  rw [h1, Nat.mod_one] at hmod
  rw [getElem_reduce, getElem_eq_toArray]
  simp only [reduceArgBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn,
    Storage.argRange_eq]
  congr 1
  have hk := inBounds_reduceKept hj
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < (Storage.toArray a.buf).size),
      (Storage.toArray a.buf)[x] = (Storage.toArray a.buf)[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_toList]
    rw [← size_toArray, size_toArray_fiber_block hm hb]
  · intro r hr1 hr2
    simp only [List.getElem_ofFn, NDArray.toList, Array.getElem_toList]
    rw [getElem_toArray_fiber_block a m hm hb]
    simp only [toArray]
    apply hX
    rw [h1, Nat.mul_one, ← hdiv, ← hmod, Nat.add_zero]

omit [LT α] [DecidableLT α] [BEq α] in
/-- `reduceArgStride` is the reduction with `argBestList better`. -/
theorem reduceArgStride_eq (better : α → α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c))
    (hn : 0 < blockMid a.shape p c) :
    a.reduceArgStride better m hm keepdims p c hb hn =
      a.reduce (argBestList better ·.toList) m hm keepdims := by
  apply NDArray.ext (by simp [reduceArgStride])
  intro j hj1 hj2
  have hj : InBounds j (reduceShape m a.shape keepdims) := hj1
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [getElem_reduce, getElem_eq_toArray]
  simp only [reduceArgStride, toArray, Storage.toArray_ofFn2, Array.getElem_ofFn]
  rw [Storage.argStride_eq _ _ _ _ _ _ _ hn]
  congr 1
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < (Storage.toArray a.buf).size),
      (Storage.toArray a.buf)[x] = (Storage.toArray a.buf)[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_toList]
    rw [← size_toArray, size_toArray_fiber_block hm hb]
  · intro r hr1 hr2
    simp only [List.getElem_ofFn, NDArray.toList, Array.getElem_toList]
    rw [getElem_toArray_fiber_block a m hm hb]
    simp only [toArray]
    apply hX
    rw [← hdiv, ← hmod, Nat.add_mul]
    ac_rfl

/-- The code of `reduceArgBest?` computes `reduceArgBest?`. -/
@[csimp] theorem reduceArgBest?_eq_reduceArgBestImpl? :
    @reduceArgBest? = @reduceArgBestImpl? := by
  funext α _ better a axis keepdims
  unfold reduceArgBest? reduceArg?
  split
  · rename_i h
    unfold reduceArgBestImpl?
    split
    · rfl
    · rename_i h'
      rw [h] at h'
      cases h'
  · rename_i m h
    unfold reduceArgBestImpl?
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
          · rw [reduceArgBlock_eq]
          · rw [reduceArgStride_eq]
        · rfl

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

/-- The mean of the entries of `a`, a fiber of a reduction whose runs have `L` entries
(`runLength`), as NumPy computes it: their sum in NumPy's order (`sumRuns L L`), divided by their
number. NaN if there are none (`0 / 0`). -/
@[expose] def meanAll (L : Nat) (a : NDArray α) : α :=
  sumRuns L L a.toList / FloatOps.ofNat a.size

/-- The mean of the entries along the axes of the mask `m`: `meanAll (runLength m a.shape)` of
each fiber, its sum in NumPy's order divided by its number of entries. This is the specification;
the code is `meanMaskImpl` (`meanMask_eq_meanMaskImpl`). -/
@[expose] noncomputable def meanMask (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) : NDArray α :=
  a.reduce (meanAll (runLength m a.shape)) m hm keepdims

/-- The code of `meanMask`: the sums of the fibers in NumPy's order (`reduceRuns`), each divided by
the number of entries of a fiber, in place. -/
@[specialize] def meanMaskImpl (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) : NDArray α :=
  (a.reduceRuns id none m hm keepdims).mapInPlace
    (· / FloatOps.ofNat (reducedShape m a.shape).size)

/-- The code of `meanMask` computes `meanMask`. -/
@[csimp] theorem meanMask_eq_meanMaskImpl : @meanMask = @meanMaskImpl := by
  funext α _ _ _ _ _ _ a m hm keepdims
  apply NDArray.ext (by simp [meanMask, meanMaskImpl, reduceRuns_eq id (B := none) (by simp)])
  intro j h1 h2
  simp only [meanMaskImpl, getElem_mapInPlace]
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

omit [Sub α] [Mul α] [LT α] [DecidableLT α] [BEq α] in
/-- The entry of `meanBlock` at `j` is the mean of the fiber of `j`, its entries added one by one
(`meanAll 1`). -/
theorem getElem_meanBlock (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (j : List Nat)
    (hj : InBounds j (a.meanBlock m hm keepdims p c hb).shape) :
    (a.meanBlock m hm keepdims p c hb)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by simpa [meanBlock] using hj))).meanAll 1 := by
  simp only [meanBlock, getElem_mapInPlace]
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
  simp only [meanRunsBlock, getElem_mapInPlace]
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
          acc + (x - y) * (x - y)).mapInPlace
        (· / Scalar.maximum (FloatOps.ofNat (blockMid a.shape pc.1 pc.2) - c) 0)
  else a.reduce (varAll (runLength m a.shape) · c) m hm keepdims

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

theorem shape_cumulativeImpl (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulativeImpl f init k hk includeInitial).shape =
      cumulativeShape a.shape k hk includeInitial := by
  unfold cumulativeImpl
  split <;> rfl

/-- The entry of `cumulativeImpl` at `j` folds, from the first one, the entries of the line through
`j` along `k` whose coordinate is below `j[k]` (at most `j[k]` without `includeInitial`). -/
theorem getElem_cumulativeImpl (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) (j : List Nat)
    (hc : InBounds j (cumulativeShape a.shape k hk includeInitial)) :
    (a.cumulativeImpl f init k hk includeInitial)[j]'(by rwa [shape_cumulativeImpl]) =
      foldFirstList f init ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape hc)).take
        (j[k]'(lt_length_of_inBounds_set hk hc) + if includeInitial then 0 else 1)) := by
  have hj0 : InBounds (j.set k 0) (a.shape.set k 1) := inBounds_set_zero_of_cumulativeShape hc
  have hjk : k < j.length := lt_length_of_inBounds_set hk hc
  have hp := inBounds_set_parts hk hc
  have ho := flatIndex_lt hp.1
  have hi := flatIndex_lt hp.2
  have hlt := getElem_lt_of_cumulativeShape hc
  have e1 : (j.set k 0).take k = j.take k := by
    rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
  have e2 : (j.set k 0).drop (k + 1) = j.drop (k + 1) := List.drop_set_of_lt (by lia)
  -- the entries of the line through `j`
  have hline : ∀ (r : Nat) (hr : r < a.shape[k]),
      (a.line k hk (j.set k 0) hj0)[r]'(by simpa using hr) =
        a.toArray[(flatIndex (a.shape.take k) (j.take k) * a.shape[k] + r) * blockInner a.shape k 1 +
          flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))]'(by
            rw [size_toArray, size_eq_block a.shape k 1, blockMid_one hk]
            exact Nat.mul_add_mul_add_lt_mul_mul ho hr hi) := by
    intro r hr
    rw [getElem_line_block]
    simp only [e1, e2]
  have ho' : flatIndex (a.shape.take k) (j.take k) < blockOuter a.shape k := ho
  have hi' : flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1)) < blockInner a.shape k 1 := hi
  have hX : ∀ {x y : Nat} (hxy : x = y) (hx : x < a.toArray.size),
      a.toArray[x] = a.toArray[y]'(hxy ▸ hx) := by
    intro x y hxy hx; subst hxy; rfl
  rw [getElem_eq_toArray]
  unfold cumulativeImpl
  split
  · rename_i hinc
    subst hinc
    simp only [↓reduceIte, Nat.add_zero] at hlt ⊢
    have hj' : j[k] < a.shape[k] + 1 := hlt
    have hq := flatIndex_set_block hk (a.shape[k] + 1) (j := j)
      (by simpa [cumulativeShape] using hc)
    have hS := Storage.scanEntry_mk f (blockOuter a.shape k) (a.shape[k] + 1) (blockInner a.shape k 1)
      2 (Storage.toArray (a.withInitialRows init (blockOuter a.shape k) a.shape[k]
        (blockInner a.shape k 1) (by rw [size_eq_block a.shape k 1, blockMid_one hk])))
      (by simp [withInitialRows, Nat.mul_assoc]) ho' hj' hi'
    simp only [toArray, Storage.toArray_scanBlock]
    simp only [cumulativeShape, ↓reduceIte]
    simp only [hq, Array.getElem_ofFn]
    simp only [hS]
    have hW := fun {t : Nat} (ht : t < a.shape[k] + 1) =>
      getElem_toArray_withInitialRows a init (blockOuter a.shape k) a.shape[k] (blockInner a.shape k 1)
        (by rw [size_eq_block a.shape k 1, blockMid_one hk]) ho' ht hi'
    split
    · rename_i h2
      rw [hW hj']
      split
      · rename_i h0
        simp only [h0, List.take_zero]
        rfl
      · rename_i h0
        have h1 : j[k] = 0 + 1 := by lia
        rw [foldFirstList_take_succ' f init _ h1 (by simp; lia)]
        rw [Nat.fold_zero, hline 0 (by lia)]
        simp only [toArray]
        exact hX (by congr 2; lia) _
    · rename_i h2
      have h1 : j[k] = (j[k] - 1) + 1 := by lia
      rw [foldFirstList_take_succ' f init _ h1 (by simp; lia)]
      rw [Nat.fold_congr (show j[k] + 1 - 2 = j[k] - 1 by lia)]
      rw [hW (by lia), hline 0 (by lia)]
      simp only [show ¬ (2 - 1 = 0) by lia, ↓reduceDIte]
      congr 1
      · funext u hu acc
        rw [hW (by lia), hline (u + 1) (by lia)]
        simp only [show ¬ (2 + u = 0) by lia, ↓reduceDIte]
        congr 1
        exact hX (by congr 2; lia) _
  · rename_i hinc
    simp only [Bool.not_eq_true] at hinc
    subst hinc
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    have hj' : j[k] < a.shape[k] := by lia
    have hq := flatIndex_set_block hk (a.shape[k]) (j := j) (by simpa [cumulativeShape] using hc)
    have hS := Storage.scanEntry_mk f (blockOuter a.shape k) a.shape[k] (blockInner a.shape k 1) 1
      (Storage.toArray a.buf) (by rw [← Storage.size_eq, a.size_buf, size_eq_block a.shape k 1,
        blockMid_one hk]) ho' hj' hi'
    simp only [toArray, Storage.toArray_scanBlock]
    simp only [cumulativeShape, Bool.false_eq_true, ↓reduceIte]
    simp only [hq, Array.getElem_ofFn]
    simp only [hS]
    rw [foldFirstList_take_succ _ _ _ _ (by simpa using hj'), hline 0 (by lia)]
    split
    · rename_i h1
      rw [Nat.fold_congr (show j[k] = 0 by lia), Nat.fold_zero]
      simp only [toArray]
      exact hX (by congr 2; lia) _
    · rename_i h1
      rw [Nat.fold_congr (show j[k] + 1 - 1 = j[k] by lia)]
      congr 1
      · funext u hu acc
        rw [hline (u + 1) (by lia)]
        simp only [toArray]
        congr 1
        exact hX (by congr 2; lia) _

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
