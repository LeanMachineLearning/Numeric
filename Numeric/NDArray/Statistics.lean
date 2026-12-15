/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Reduce
public import Numeric.NDArray.Elementwise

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

@[expose] public section

universe u v

namespace Numeric

open Shape

/-! ### Folds of lists -/

section Lists

variable {α : Type u}

/-- Folds `f` over a list from its first element, or returns `init` for the empty list. This is the
order of NumPy's reductions and accumulations without an initial value (`NDArray.foldFirst`). -/
def foldFirstList (f : α → α → α) (init : α) : List α → α
  | [] => init
  | x :: xs => xs.foldl f x

/-- The folds of the prefixes of a list, from the shortest: the entry at `i` is
`foldFirstList f init (l.take i)` (`getElem_scanFirst`). -/
def scanFirst (f : α → α → α) (init : α) : List α → List α
  | [] => [init]
  | x :: xs => init :: xs.scanl f x

@[simp] theorem length_scanFirst (f : α → α → α) (init : α) (l : List α) :
    (scanFirst f init l).length = l.length + 1 := by
  cases l <;> simp [scanFirst]

theorem getElem_scanFirst (f : α → α → α) (init : α) (l : List α) (i : Nat)
    (h : i < (scanFirst f init l).length) :
    (scanFirst f init l)[i] = foldFirstList f init (l.take i) := by
  cases l with
  | nil =>
    have hi : i = 0 := by simp [scanFirst] at h; lia
    subst hi
    rfl
  | cons x xs =>
    cases i with
    | zero => rfl
    | succ i => simp [scanFirst, foldFirstList, List.getElem_scanl]

/-- The step of `argBestList`: the state is the position of the best element so far, the best
element so far, and the position of the next element. -/
def argBestStep (better : α → α → Bool) (acc : Nat × α × Nat) (y : α) : Nat × α × Nat :=
  if better y acc.2.1 then (acc.2.2, y, acc.2.2 + 1) else (acc.1, acc.2.1, acc.2.2 + 1)

/-- The position of the best element of a list: scanning from the first element, an element `y`
replaces the best element `b` so far when `better y b`. `0` for the empty list. -/
def argBestList (better : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (xs.foldl (argBestStep better) (0, x, 1)).1

theorem argBestStep_foldl (better : α → α → Bool) (ys : List α) (p : Nat) (b : α) (n : Nat)
    (h : p < n) :
    (ys.foldl (argBestStep better) (p, b, n)).1 < n + ys.length ∧
      (ys.foldl (argBestStep better) (p, b, n)).2.2 = n + ys.length := by
  induction ys generalizing p b n with
  | nil => simpa using h
  | cons y ys ih =>
    have step : argBestStep better (p, b, n) y =
        if better y b then (n, y, n + 1) else (p, b, n + 1) := rfl
    simp only [List.foldl_cons, List.length_cons, step]
    split
    · have := ih n y (n + 1) (by lia)
      exact ⟨by lia, by lia⟩
    · have := ih p b (n + 1) (by lia)
      exact ⟨by lia, by lia⟩

/-- The position returned by `argBestList` is a position of the list, if it is not empty. -/
theorem argBestList_lt (better : α → α → Bool) {l : List α} (hl : l ≠ []) :
    argBestList better l < l.length := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    have := (argBestStep_foldl better xs 0 x 1 (by lia)).1
    simp only [argBestList, List.length_cons]
    lia

end Lists

namespace Scalar

variable {α : Type u} [LT α] [DecidableLT α] [BEq α]

/-- The order of NumPy's `argmax`: `y` replaces the maximum `b` so far when `y > b`, or when `y` is
NaN and `b` is not. -/
def argmaxBetter (y b : α) : Bool := decide (b < y) || (!(y == y) && b == b)

/-- The order of NumPy's `argmin`: `y` replaces the minimum `b` so far when `y < b`, or when `y` is
NaN and `b` is not. -/
def argminBetter (y b : α) : Bool := decide (y < b) || (!(y == y) && b == b)

end Scalar

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

theorem foldFirst_eq_foldFirstList (f : α → α → α) (init : α) (a : NDArray α) :
    a.foldFirst f init = foldFirstList f init a.toList := by
  rw [foldFirst_eq]
  split <;> simp_all [foldFirstList]

/-! ### Reductions along axes given as in the array API -/

theorem shape_reduceAxes (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.reduceAxes φ axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [reduceAxes_eq φ a h, shape_reduce]

/-- The entry of `reduceAxes` at `j` is `φ` of the fiber of `j`. -/
theorem getElem_reduceAxes (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduceAxes φ axis keepdims).shape) :
    (a.reduceAxes φ axis keepdims)[j] =
      φ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_reduceAxes φ a h keepdims ▸ hj))) := by
  rw [getElem_of_eq (reduceAxes_eq φ a h keepdims), getElem_reduce]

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

theorem reduceNonempty?_eq (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.reduceNonempty? φ axis keepdims = some (a.reduce φ m (length_axisMask h) keepdims) := by
  unfold reduceNonempty?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i m' h'
    rw [h] at h'
    cases h'
    simp only [hm, ↓reduceIte]

/-- `reduceNonempty?` succeeds exactly when the axes are valid and the fibers are not empty. -/
theorem isSome_reduceNonempty? (φ : NDArray α → β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    (a.reduceNonempty? φ axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 := by
  constructor
  · intro hs
    unfold reduceNonempty? at hs
    split at hs
    · simp at hs
    · rename_i m h
      refine ⟨m, h, fun h0 => ?_⟩
      simp [h0] at hs
  · rintro ⟨m, h, hm⟩
    rw [reduceNonempty?_eq φ a h hm]
    rfl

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

/-- `max?` is the reduction whose entry at `j` is the fold of the fiber of `j` with
`Scalar.maximum` from its first entry (`getElem_reduce`, `foldFirst_eq_foldFirstList`). The fibers
are not empty, so `default` is never used. -/
theorem max?_eq (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0) (keepdims : Bool) :
    a.max? axis keepdims =
      some (a.reduce (·.foldFirst Scalar.maximum default) m (length_axisMask h) keepdims) :=
  reduceNonempty?_eq _ a h hm keepdims

/-- `min?` is the reduction whose entry at `j` is the fold of the fiber of `j` with
`Scalar.minimum` from its first entry. -/
theorem min?_eq (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0) (keepdims : Bool) :
    a.min? axis keepdims =
      some (a.reduce (·.foldFirst Scalar.minimum default) m (length_axisMask h) keepdims) :=
  reduceNonempty?_eq _ a h hm keepdims

theorem isSome_max? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.max? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceNonempty? _ a axis keepdims

theorem isSome_min? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.min? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceNonempty? _ a axis keepdims

theorem max_eq (a : NDArray α) {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (h : a.max? axis keepdims = some r) : a.max axis keepdims = r := by
  unfold max
  split <;> simp_all

theorem min_eq (a : NDArray α) {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (h : a.min? axis keepdims = some r) : a.min axis keepdims = r := by
  unfold min
  split <;> simp_all

end MaxMin

/-! ### Position of the maximum and of the minimum -/

/-- The mask of the axis argument of `argmax` and `argmin`: `none` reduces all axes. As in NumPy, a
0-dimensional array counts as a 1-dimensional one for the axis, which can then be `0` or `-1`. -/
def argAxisMask (ndim : Nat) (axis : Option Int) : Option (List Bool) :=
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

theorem reduceArg?_eq (φ : NDArray α → Nat) (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.reduceArg? φ axis keepdims = some (a.reduce φ m (length_argAxisMask h) keepdims) := by
  unfold reduceArg?
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i m' h'
    rw [h] at h'
    cases h'
    simp only [hm, ↓reduceIte]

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

theorem argmax?_eq (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.argmax? axis keepdims =
      some (a.reduce (argBestList Scalar.argmaxBetter ·.toList) m (length_argAxisMask h)
        keepdims) :=
  reduceArg?_eq _ a h hm keepdims

theorem argmin?_eq (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.argmin? axis keepdims =
      some (a.reduce (argBestList Scalar.argminBetter ·.toList) m (length_argAxisMask h)
        keepdims) :=
  reduceArg?_eq _ a h hm keepdims

theorem argmax_eq (a : NDArray α) {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (h : a.argmax? axis keepdims = some r) : a.argmax axis keepdims = r := by
  unfold argmax
  split <;> simp_all

theorem argmin_eq (a : NDArray α) {axis : Option Int} {keepdims : Bool} {r : NDArray Nat}
    (h : a.argmin? axis keepdims = some r) : a.argmin axis keepdims = r := by
  unfold argmin
  split <;> simp_all

end ArgMaxMin

/-! ### Mean, variance and standard deviation -/

section Mean

variable [FloatOps α] [Add α] [Div α] [Zero α]

/-- The mean of the entries of `a`: their sum, from `0` in row-major order, divided by their
number. NaN if there are none (`0 / 0`). -/
def meanAll (a : NDArray α) : α := a.foldl (· + ·) 0 / FloatOps.ofNat a.size

/-- The mean of the entries along the axes `axis` (all of them if `none`): `meanAll` of each fiber.
Panics if an axis is out of range or repeated. NumPy's `mean` of an integer array converts it to
`float64` first. -/
@[specialize] def mean (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxes meanAll axis keepdims

theorem shape_mean (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.mean axis keepdims).shape = reduceShape m a.shape keepdims :=
  shape_reduceAxes _ a h keepdims

theorem getElem_mean (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.mean axis keepdims).shape) :
    (a.mean axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_mean a h keepdims ▸ hj))).meanAll :=
  getElem_reduceAxes _ a h keepdims j hj

end Mean

section Var

variable [FloatOps α] [Add α] [Sub α] [Mul α] [Div α] [Zero α] [LT α] [DecidableLT α]
  [BEq α]

/-- The variance of the entries of `a` with the correction `c`: the sum of the squares of the
deviations from `meanAll a`, from `0` in row-major order, divided by `max (n - c) 0`, where `n` is
the number of entries, as NumPy computes it. -/
def varAll (a : NDArray α) (c : α) : α :=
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

theorem shape_var (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) :
    (a.var axis correction keepdims).shape = reduceShape m a.shape keepdims :=
  shape_reduceAxes _ a h keepdims

theorem getElem_var (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.var axis correction keepdims).shape) :
    (a.var axis correction keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_var a h correction keepdims ▸ hj))).varAll correction :=
  getElem_reduceAxes _ a h keepdims j hj

theorem shape_std (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) :
    (a.std axis correction keepdims).shape = reduceShape m a.shape keepdims :=
  shape_reduceAxes _ a h keepdims

theorem getElem_std (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (correction : α) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.std axis correction keepdims).shape) :
    (a.std axis correction keepdims)[j] =
      FloatOps.sqrt ((a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_std a h correction keepdims ▸ hj))).varAll correction) := by
  have hj' : InBounds j (NDArray.sqrt (a.var axis correction keepdims)).shape := hj
  show (NDArray.sqrt (a.var axis correction keepdims))[j]'hj' = _
  rw [getElem_sqrt]
  exact congrArg FloatOps.sqrt (getElem_var a h correction keepdims j hj')

end Var

/-! ### Cumulative sums and products -/

/-- Changing the coordinate `k` of a valid multi-index of `s.set k x` to a coordinate below `y`
gives a valid multi-index of `s.set k y`. -/
theorem _root_.Numeric.InBounds.set {j : List Nat} {s : Shape} {k x y t : Nat}
    (h : InBounds j (s.set k x)) (ht : t < y) : InBounds (j.set k t) (s.set k y) := by
  induction j generalizing s k with
  | nil =>
    cases s with
    | nil => simp
    | cons n s => cases k <;> simp at h
  | cons i j ih =>
    cases s with
    | nil => simp at h
    | cons n s =>
      cases k with
      | zero => simp_all
      | succ k =>
        simp only [List.set_cons_succ, inBounds_cons_cons] at h ⊢
        exact ⟨h.1, ih h.2⟩

theorem inBounds_set_of_lt {j : List Nat} {s : Shape} {k x t : Nat} (hk : k < s.length)
    (h : InBounds j (s.set k x)) (ht : t < s[k]) : InBounds (j.set k t) s := by
  have := h.set (y := s[k]) ht
  rwa [List.set_getElem_self] at this

theorem lt_length_of_inBounds_set {j : List Nat} {s : Shape} {k x : Nat} (hk : k < s.length)
    (h : InBounds j (s.set k x)) : k < j.length := by
  rw [h.length_eq, List.length_set]
  exact hk

/-- The entries of `a` along the axis `k` through the multi-index `j`: the list of the
`a[j.set k i]` for `i < a.shape[k]`. Only the coordinates of `j` other than `k` matter. -/
def line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) : List α :=
  List.ofFn fun i : Fin (a.shape[k]'hk) => a[j.set k i]'(inBounds_set_of_lt hk hj i.2)

@[simp] theorem length_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) : (a.line k hk j hj).length = a.shape[k]'hk := by
  simp [line]

theorem getElem_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) (i : Nat) (hi : i < (a.line k hk j hj).length) :
    (a.line k hk j hj)[i] =
      a[j.set k i]'(inBounds_set_of_lt hk hj (by simpa using hi)) := by
  simp [line]

theorem line_congr (a : NDArray α) (k : Nat) (hk : k < a.ndim) {j j' : List Nat} (hjj : j = j')
    (hj : InBounds j (a.shape.set k 1)) : a.line k hk j hj = a.line k hk j' (hjj ▸ hj) := by
  subst hjj; rfl

/-- The shape of a cumulative fold along the axis `k`: one more entry along `k` with
`includeInitial`. -/
def cumulativeShape (s : Shape) (k : Nat) (hk : k < s.length) (includeInitial : Bool) : Shape :=
  s.set k (if includeInitial then s[k] + 1 else s[k])

theorem inBounds_set_zero_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) : InBounds (j.set k 0) (s.set k 1) :=
  hj.set Nat.one_pos

theorem getElem_lt_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) :
    j[k]'(lt_length_of_inBounds_set hk hj) + (if includeInitial then 0 else 1) < s[k] + 1 := by
  have := hj.getElem_lt k (lt_length_of_inBounds_set hk hj)
  simp only [cumulativeShape, List.getElem_set_self] at this
  split <;> simp_all <;> lia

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

@[simp] theorem shape_cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulative f init k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  rfl

/-- The entry of a cumulative fold at `j` folds, from the first one, the entries of the line through
`j` along `k` whose coordinate is below `j[k]` (at most `j[k]` without `includeInitial`). -/
theorem getElem_cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulative f init k hk includeInitial).shape) :
    (a.cumulative f init k hk includeInitial)[j] =
      foldFirstList f init ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape hj)).take
        (j[k]'(lt_length_of_inBounds_set hk hj) + if includeInitial then 0 else 1)) := by
  have hj' : InBounds (j.set k 0) (a.shape.set k 1) := inBounds_set_zero_of_cumulativeShape hj
  have hlt := getElem_lt_of_cumulativeShape hj
  simp only [cumulative, getElem_ofFn, Array.getElem_ofFn]
  rw [line_congr a k hk (unflattenIndex_flatIndex hj')]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some, getElem_scanFirst]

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

@[simp] theorem shape_cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeSum k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  rfl

theorem getElem_cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeSum k hk includeInitial).shape) :
    (a.cumulativeSum k hk includeInitial)[j] =
      foldFirstList (· + ·) 0
        ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape hj)).take
          (j[k]'(lt_length_of_inBounds_set hk hj) + if includeInitial then 0 else 1)) :=
  getElem_cumulative _ _ a k hk includeInitial j hj

@[simp] theorem shape_cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeProd k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  rfl

theorem getElem_cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeProd k hk includeInitial).shape) :
    (a.cumulativeProd k hk includeInitial)[j] =
      foldFirstList (· * ·) 1
        ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape hj)).take
          (j[k]'(lt_length_of_inBounds_set hk hj) + if includeInitial then 0 else 1)) :=
  getElem_cumulative _ _ a k hk includeInitial j hj

/-- The axis of a cumulative fold given as in the array API: `none` is allowed for arrays with at
most one axis. A 0-dimensional array counts as a 1-dimensional array of length `1`, as in NumPy. -/
def cumulativeAxis? (ndim : Nat) (axis : Option Int) : Option Nat :=
  match axis with
  | none => if ndim ≤ 1 then some 0 else none
  | some k => normalizeAxis (Nat.max ndim 1) k

/-- The array itself if it has an axis, otherwise the 1-dimensional array of its entry: NumPy's
accumulations treat a 0-dimensional array as a 1-dimensional one. -/
def atLeast1d (a : NDArray α) : NDArray α :=
  if h : a.ndim = 0 then a.reshape [1] (by simp [List.eq_nil_of_length_eq_zero h]) else a

theorem atLeast1d_of_ne (a : NDArray α) (h : a.ndim ≠ 0) : a.atLeast1d = a := by
  simp [atLeast1d, h]

/-- The cumulative fold of `f` along the axis `axis`, given as in the array API, or `none` if the
axis is invalid. A 0-dimensional array is first made 1-dimensional (`atLeast1d`), as in NumPy. -/
def cumulative? (f : α → α → α) (init : α) (a : NDArray α) (axis : Option Int := none)
    (includeInitial : Bool := false) : Option (NDArray α) :=
  match cumulativeAxis? a.atLeast1d.ndim axis with
  | none => none
  | some k =>
    if hk : k < a.atLeast1d.ndim then some (a.atLeast1d.cumulative f init k hk includeInitial)
    else none

/-- On an array with an axis, `cumulative?` succeeds exactly when the axis is valid, and is then
`cumulative`. -/
theorem cumulative?_eq (f : α → α → α) (init : α) (a : NDArray α) {axis : Option Int} {k : Nat}
    (h : cumulativeAxis? a.ndim axis = some k) (hk : k < a.ndim) (includeInitial : Bool) :
    a.cumulative? f init axis includeInitial = some (a.cumulative f init k hk includeInitial) := by
  have h0 : a.ndim ≠ 0 := by lia
  unfold cumulative?
  have e := atLeast1d_of_ne a h0
  split
  · rename_i h'
    rw [e, h] at h'
    cases h'
  · rename_i k' h'
    rw [e, h] at h'
    cases h'
    have hk' : k < a.atLeast1d.ndim := by rw [e]; exact hk
    simp only [hk', ↓reduceDIte, Option.some.injEq]
    congr 1 <;> simp [e]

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
