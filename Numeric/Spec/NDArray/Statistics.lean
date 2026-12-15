/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Statistics
import all Numeric.NDArray.Statistics
public import Numeric.Spec.NDArray.Reduce
public import Numeric.Spec.NDArray.Elementwise
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Elementwise
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Statistics`

The theorems about the definitions of `Numeric.NDArray.Statistics`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Statistics`.
-/

public section


universe u v

namespace Numeric

open Shape

/-! ### Folds of lists -/

section Lists

variable {α : Type u}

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

theorem argBestStep_foldl (better : α → α → Bool) (ys : List α) (p : Nat) (b : α) (n : Nat)
    (h : p < n) :
    (ys.foldl (argBestStep better) (p, b, n)).1 < n + ys.length ∧
      (ys.foldl (argBestStep better) (p, b, n)).2.2 = n + ys.length := by
  induction ys generalizing p b n with
  | nil => simpa using h
  | cons y ys ih =>
    have step : argBestStep better (p, b, n) y =
        if better y b then (n, y, n + 1) else (p, b, n + 1) := by rfl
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

theorem getElem_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) (i : Nat) (hi : i < (a.line k hk j hj).length) :
    (a.line k hk j hj)[i] =
      a[j.set k i]'(inBounds_set_of_lt hk hj (by simpa using hi)) := by
  simp [line]

theorem line_congr (a : NDArray α) (k : Nat) (hk : k < a.ndim) {j j' : List Nat} (hjj : j = j')
    (hj : InBounds j (a.shape.set k 1)) : a.line k hk j hj = a.line k hk j' (hjj ▸ hj) := by
  subst hjj; rfl

theorem getElem_lt_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) :
    j[k]'(lt_length_of_inBounds_set hk hj) + (if includeInitial then 0 else 1) < s[k] + 1 := by
  have := hj.getElem_lt k (lt_length_of_inBounds_set hk hj)
  simp only [cumulativeShape, List.getElem_set_self] at this
  split <;> simp_all <;> lia

@[simp] theorem shape_cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat)
    (hk : k < a.ndim) (includeInitial : Bool) :
    (a.cumulative f init k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial := by rfl

/-- The entry of a cumulative fold at `j` folds, from the first one, the entries of the line through
`j` along `k` whose coordinate is below `j[k]` (at most `j[k]` without `includeInitial`). -/
theorem getElem_cumulative (f : α → α → α) (init : α) (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulative f init k hk includeInitial).shape) :
    (a.cumulative f init k hk includeInitial)[j] =
      foldFirstList f init ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).take
        (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) := by
  have hj' : InBounds (j.set k 0) (a.shape.set k 1) := inBounds_set_zero_of_cumulativeShape hj
  have hlt := getElem_lt_of_cumulativeShape hj
  simp only [cumulative, getElem_ofFn, Array.getElem_ofFn]
  rw [line_congr a k hk (unflattenIndex_flatIndex hj')]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simpa using hlt), Option.getD_some, getElem_scanFirst]

@[simp] theorem shape_cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeSum k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial := by rfl

theorem getElem_cumulativeSum [Add α] [Zero α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeSum k hk includeInitial).shape) :
    (a.cumulativeSum k hk includeInitial)[j] =
      foldFirstList (· + ·) 0
        ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) :=
  getElem_cumulative _ _ a k hk includeInitial j hj

@[simp] theorem shape_cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeProd k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial := by rfl

theorem getElem_cumulativeProd [Mul α] [One α] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeProd k hk includeInitial).shape) :
    (a.cumulativeProd k hk includeInitial)[j] =
      foldFirstList (· * ·) 1
        ((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) :=
  getElem_cumulative _ _ a k hk includeInitial j hj

theorem atLeast1d_of_ne (a : NDArray α) (h : a.ndim ≠ 0) : a.atLeast1d = a := by
  simp [atLeast1d, h]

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

end NDArray

end Numeric
