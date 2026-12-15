/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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
* `mean` sums each fiber from `0` in row-major order and divides by its number of entries; `var`
  sums the squared deviations from the mean in the same order and divides by
  `max (n - correction) 0`; `std` is the square root of `var`. NumPy sums floats pairwise, so for
  long fibers the last bits can differ.
* `argmax` and `argmin` return the position of the first maximum (minimum) in the fiber, in
  row-major order; a NaN counts as larger (smaller) than every number, so the position of the first
  NaN is returned if there is one, as in NumPy.
* `cumulativeSum` and `cumulativeProd` keep the shape, except that with `includeInitial` the axis
  gets one more entry. The entry at `j` folds the entries of the line through `j` along the axis
  whose coordinate is below `j[k]` (or at most `j[k]` without `includeInitial`), from the first
  one; the empty fold is `0` (or `1`). This is NumPy's order: the cumulative sum of `[-0.0]` is
  `[-0.0]`.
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

/-! ### Maximum and minimum -/

section MaxMin

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α]

/-- The maximum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.maximum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. -/
@[specialize] def max? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceNonempty? (·.foldFirst Scalar.maximum default) axis keepdims

/-- The minimum of the entries along the axes `axis` (all of them if `none`): each fiber is folded
with `Scalar.minimum` in row-major order, from its first entry, so that NaNs propagate. Returns
`none` if an axis is out of range or repeated, or if the fibers are empty, where NumPy raises. -/
@[specialize] def min? (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray α) :=
  a.reduceNonempty? (·.foldFirst Scalar.minimum default) axis keepdims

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

/-- The position of the first maximum along the axis `axis`, in each fiber; with `axis = none`, the
position in the row-major order of all the entries. A NaN counts as larger than every number, so the
first NaN wins (`Scalar.argmaxBetter`). Returns `none` if the axis is out of range or if the fibers
are empty, where NumPy raises. -/
@[specialize] def argmax? (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) :
    Option (NDArray Nat) :=
  a.reduceArg? (argBestList Scalar.argmaxBetter ·.toList) axis keepdims

/-- The position of the first minimum along the axis `axis`, in each fiber; with `axis = none`, the
position in the row-major order of all the entries. A NaN counts as smaller than every number, so
the first NaN wins (`Scalar.argminBetter`). Returns `none` if the axis is out of range or if the
fibers are empty, where NumPy raises. -/
@[specialize] def argmin? (a : NDArray α) (axis : Option Int := none) (keepdims : Bool := false) :
    Option (NDArray Nat) :=
  a.reduceArg? (argBestList Scalar.argminBetter ·.toList) axis keepdims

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

variable [FloatOps α] [Add α] [Div α] [Zero α]

/-- The mean of the entries of `a`: their sum, from `0` in row-major order, divided by their
number. NaN if there are none (`0 / 0`). -/
@[expose] def meanAll (a : NDArray α) : α := a.foldl (· + ·) 0 / FloatOps.ofNat a.size

/-- The mean of the entries along the axes `axis` (all of them if `none`): `meanAll` of each fiber.
Panics if an axis is out of range or repeated. NumPy's `mean` of an integer array converts it to
`float64` first. -/
@[specialize] def mean (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxes meanAll axis keepdims

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [LT α] [DecidableLT α]
  [BEq α]

/-- The variance of the entries of `a` with the correction `c`: the sum of the squares of the
deviations from `meanAll a`, from `0` in row-major order, divided by `max (n - c) 0`, where `n` is
the number of entries, as NumPy computes it. -/
@[expose] def varAll (a : NDArray α) (c : α) : α :=
  let μ := a.meanAll
  a.foldl (fun s x => s + (x - μ) * (x - μ)) 0 / Scalar.maximum (FloatOps.ofNat a.size - c) 0

/-- The variance of the entries along the axes `axis` (all of them if `none`), with the correction
`correction` (NumPy's `ddof`): `varAll` of each fiber. Panics if an axis is out of range or
repeated. -/
@[specialize] def var (a : NDArray α) (axis : Option (List Int) := none) (correction : α := 0)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxes (varAll · correction) axis keepdims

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

/-- The cumulative fold of `f` along the axis `k`: the shape is that of `a`, with one more entry
along `k` with `includeInitial`; the entry at `j` folds the first `j[k]` entries (`j[k] + 1`
without `includeInitial`) of the line of `a` through `j` along `k`, from the first one, and is
`init` for an empty prefix (`getElem_cumulative`).

Each line is scanned once: the result is computed in time proportional to its size. -/
@[specialize] def cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool := false) : NDArray α :=
  let t : Shape := a.shape.set k 1
  -- The scan of each line, indexed by the multi-indices of `t`.
  let scans : Array (Array α) := Array.ofFn fun p : Fin t.size =>
    (scanFirst f init (a.line k hk (unflattenIndex t p) (inBounds_unflattenIndex p.2))).toArray
  ofFn (cumulativeShape a.shape k hk includeInitial) fun j hj =>
    (scans[flatIndex t (j.set k 0)]'(by
      simpa [scans] using flatIndex_lt (inBounds_set_zero_of_cumulativeShape hj))).getD
      (j[k]'(lt_length_of_inBounds_set hk hj) + if includeInitial then 0 else 1) init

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
def cumulative? (f : α → α → α) (init : α) (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  match cumulativeAxis? a.atLeast1d.ndim axis with
  | none => none
  | some k =>
    if hk : k < a.atLeast1d.ndim then some (a.atLeast1d.cumulative f init k hk includeInitial)
    else none

/-- The cumulative sum along the axis `axis`, given as in the array API, or `none` if the axis is
invalid (`cumulative?`). -/
def cumulativeSum? [Add α] [Zero α] (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  a.cumulative? (· + ·) 0 axis includeInitial

/-- The cumulative product along the axis `axis`, given as in the array API, or `none` if the axis
is invalid (`cumulative?`). -/
def cumulativeProd? [Mul α] [One α] (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  a.cumulative? (· * ·) 1 axis includeInitial

end NDArray

end Numeric
