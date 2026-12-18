/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.NanStats
public import Numeric.Properties.NDArray.Statistics
import all Numeric.NDArray.NanStats

/-!
# Properties of `Numeric.NDArray.NanStats`

The functions of `Numeric.NDArray.NanStats` are the reductions of `Numeric.NDArray.Statistics` and
`Numeric.AnyReduce` with NaN-ignoring folds or after replacing the NaNs. The theorems on the order of
the results assume `LawfulNaNOrder α` and `LawfulHasNaN α` (`HasNaN.isNaN` detects the NaNs of the
order), which hold for the integer types, `Bool`, `Float` and `Float32`.

* `nanmax?`, `nanmin?`: `isSome_nanmax?` (when they succeed), `shape_nanmax?`, `getElem_nanmax?`
  (the fold of the fiber with `fmax`), `getElem_nanmax?_mem` (an entry of the fiber),
  `getElem_nanmax?_of_exists` (when the fiber has a number, the entry is a number `≥` every number
  of the fiber: the maximum, NaNs ignored), `isNaN_getElem_nanmax?` (NaN for a fiber of NaNs),
  `nanmax?_none`; the same for `nanmin?`.
* `nanargmax?`, `nanargmin?`: `nanargmax?_eq_none_iff` (with a valid axis and nonempty fibers, they
  fail exactly when a fiber has only NaNs, `hasAllNaNFiber_iff`), `shape_nanargmax?`,
  `getElem_nanargmax?` (`argmax` of the fiber with NaNs replaced by `-∞`). For `Float`,
  `isFirstNanMax_getElem_nanargmax?`: in a fiber with a number above `-∞`, the entry is the first
  position of a maximum of the numbers of the fiber (`IsFirstNanMax`); the same for `nanargmin?`.
* `ptp?`: `isSome_ptp?`, `shape_ptp?`, `getElem_ptp?` (the maximum minus the minimum of the fiber).
* `getElem_nanmean?`: the entry of `nanmean?` is `NanMeanOps.meanOf` of the fiber (the mean of its
  entries that are not NaN, in order).
* `nansum?_eq`, `nanprod?_eq`, `nancumsum?_none`, `nancumsum?_some`, `nancumprod?_none`,
  `nancumprod?_some`: these functions are the reductions and accumulations of the array with its NaNs
  replaced, described by the theorems of `Numeric.Properties.AnyReduce` and
  `Numeric.Properties.NDArray.Statistics`.
-/

public section

namespace Numeric

theorem fmaxEntry_of_isNaN {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α)
    (h : HasNaN.isNaN b = true) : fmaxEntry a b = a := by
  simp [fmaxEntry, h]

theorem fminEntry_of_isNaN {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α)
    (h : HasNaN.isNaN b = true) : fminEntry a b = a := by
  simp [fminEntry, h]

/-- On a type without NaNs that is totally preordered, `fmax` is the maximum (the first argument on
ties). -/
theorem fmaxEntry_of_not_isNaN {α : Type} [LE α] [DecidableLE α] [HasNaN α] (a b : α)
    (h : HasNaN.isNaN b = false) : fmaxEntry a b = if b ≤ a then a else b := by
  simp [fmaxEntry, h]

/-! ### NaN tests -/

/-- `HasNaN.isNaN` detects the NaNs of the order laws `LawfulNaNOrder`: the elements `x` with
`(x == x) = false`. Instances: the integer types, `Bool`, `Float` and `Float32`. -/
class LawfulHasNaN (α : Type) [HasNaN α] [BEq α] : Prop where
  isNaN_eq : ∀ x : α, HasNaN.isNaN x = !(x == x)

namespace LawfulHasNaN

variable {α : Type} [HasNaN α] [BEq α] [LawfulHasNaN α]

/-- An element is not NaN exactly when it is `==` to itself. -/
theorem beq_self_iff (x : α) : (x == x) = true ↔ HasNaN.isNaN x = false := by
  rw [isNaN_eq]; cases x == x <;> simp

/-- An element is NaN exactly when it is not `==` to itself. -/
theorem beq_self_eq_false_iff (x : α) : (x == x) = false ↔ HasNaN.isNaN x = true := by
  rw [isNaN_eq]; cases x == x <;> simp

/-- A type with a reflexive `==` and no NaN. -/
theorem of_reflBEq (α : Type) [HasNaN α] [BEq α] [ReflBEq α] (h : ∀ x : α, HasNaN.isNaN x = false) :
    LawfulHasNaN α where
  isNaN_eq x := by simp [h x]

end LawfulHasNaN

/-! The NaNs of `Float` and `Float32` are the floats not `==` to themselves
(`Float.beq_self_eq_not_isNaN`); the integer types and `Bool` have no NaN. -/

instance : LawfulHasNaN Float :=
  ⟨fun x => by rw [Float.beq_self_eq_not_isNaN]; simp [HasNaN.isNaN]⟩
instance : LawfulHasNaN Float32 :=
  ⟨fun x => by rw [Float32.beq_self_eq_not_isNaN]; simp [HasNaN.isNaN]⟩
instance : LawfulHasNaN Bool := .of_reflBEq Bool fun _ => rfl
instance : LawfulHasNaN Int8 := .of_reflBEq Int8 fun _ => rfl
instance : LawfulHasNaN Int16 := .of_reflBEq Int16 fun _ => rfl
instance : LawfulHasNaN Int32 := .of_reflBEq Int32 fun _ => rfl
instance : LawfulHasNaN Int64 := .of_reflBEq Int64 fun _ => rfl
instance : LawfulHasNaN UInt8 := .of_reflBEq UInt8 fun _ => rfl
instance : LawfulHasNaN UInt16 := .of_reflBEq UInt16 fun _ => rfl
instance : LawfulHasNaN UInt32 := .of_reflBEq UInt32 fun _ => rfl
instance : LawfulHasNaN UInt64 := .of_reflBEq UInt64 fun _ => rfl

/-! ### `fmax` and `fmin` -/

section Fmax

variable {α : Type} [LE α] [DecidableLE α] [HasNaN α]

/-- NumPy's `fmax` returns one of its arguments. -/
theorem fmaxEntry_eq_or (a b : α) : fmaxEntry a b = a ∨ fmaxEntry a b = b := by
  unfold fmaxEntry; split <;> simp

/-- NumPy's `fmin` returns one of its arguments. -/
theorem fminEntry_eq_or (a b : α) : fminEntry a b = a ∨ fminEntry a b = b := by
  unfold fminEntry; split <;> simp

variable [LT α] [BEq α] [LawfulNaNOrder α] [LawfulHasNaN α]

/-- The fold with `fmax` of a list with a number that is not NaN is a number, `≥` all the numbers of
the list that are not NaN. -/
theorem foldl_fmaxEntry {x : α} {xs : List α} (h : ∃ z ∈ x :: xs, HasNaN.isNaN z = false) :
    HasNaN.isNaN (xs.foldl fmaxEntry x) = false ∧
      ∀ z ∈ x :: xs, HasNaN.isNaN z = false → z ≤ xs.foldl fmaxEntry x := by
  induction xs generalizing x with
  | nil =>
    have hx : HasNaN.isNaN x = false := by simpa using h
    refine ⟨hx, fun z hz _ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    exact LawfulNaNOrder.le_refl ((LawfulHasNaN.beq_self_iff _).2 hx)
  | cons y ys ih =>
    rw [List.foldl_cons]
    cases hx : HasNaN.isNaN x
    · -- `x` is a number: so is `fmaxEntry x y`, which is `≥ x` and `≥ y` when `y` is a number.
      have hx' := (LawfulHasNaN.beq_self_iff x).2 hx
      have hxy : HasNaN.isNaN (fmaxEntry x y) = false ∧ x ≤ fmaxEntry x y ∧
          (HasNaN.isNaN y = false → y ≤ fmaxEntry x y) := by
        unfold fmaxEntry
        by_cases hyx : y ≤ x
        · simp only [hyx, decide_true, Bool.true_or, ↓reduceIte]
          exact ⟨hx, LawfulNaNOrder.le_refl hx', fun _ => trivial⟩
        · cases hy : HasNaN.isNaN y
          · have hy' := (LawfulHasNaN.beq_self_iff y).2 hy
            simp only [hyx, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hy, (LawfulNaNOrder.le_total hx' hy').resolve_right hyx,
              fun _ => LawfulNaNOrder.le_refl hy'⟩
          · simp only [hyx, decide_false, Bool.or_true, ↓reduceIte]
            exact ⟨hx, LawfulNaNOrder.le_refl hx', fun h => absurd h (by simp)⟩
      obtain ⟨hR, hle⟩ := ih ⟨_, List.mem_cons_self, hxy.1⟩
      refine ⟨hR, fun z hz hzn => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact LawfulNaNOrder.le_trans hxy.2.1 (hle _ List.mem_cons_self hxy.1)
      · exact LawfulNaNOrder.le_trans (hxy.2.2 hzn) (hle _ List.mem_cons_self hxy.1)
      · exact hle z (List.mem_cons_of_mem _ hz) hzn
    · cases hy : HasNaN.isNaN y
      · -- `x` is NaN and `y` is a number: `fmaxEntry x y = y`.
        have hxn := (LawfulHasNaN.beq_self_eq_false_iff x).2 hx
        have e : fmaxEntry x y = y := by
          simp [fmaxEntry, LawfulNaNOrder.not_le_of_nan_right (x := y) hxn, hy]
        rw [e]
        obtain ⟨hR, hle⟩ := ih ⟨_, List.mem_cons_self, hy⟩
        refine ⟨hR, fun z hz hzn => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · rw [hx] at hzn; cases hzn
        · exact hle _ List.mem_cons_self hzn
        · exact hle z (List.mem_cons_of_mem _ hz) hzn
      · -- `x` and `y` are NaN: `fmaxEntry x y = x`, and a number is in `ys`.
        have e : fmaxEntry x y = x := by simp [fmaxEntry, hy]
        rw [e]
        have h' : ∃ z ∈ x :: ys, HasNaN.isNaN z = false := by
          obtain ⟨z, hz, hzn⟩ := h
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · rw [hx] at hzn; cases hzn
          · rw [hy] at hzn; cases hzn
          · exact ⟨z, List.mem_cons_of_mem _ hz, hzn⟩
        obtain ⟨hR, hle⟩ := ih h'
        refine ⟨hR, fun z hz hzn => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · rw [hx] at hzn; cases hzn
        · rw [hy] at hzn; cases hzn
        · exact hle z (List.mem_cons_of_mem _ hz) hzn

/-- The fold with `fmin` of a list with a number that is not NaN is a number, `≤` all the numbers of
the list that are not NaN. -/
theorem foldl_fminEntry {x : α} {xs : List α} (h : ∃ z ∈ x :: xs, HasNaN.isNaN z = false) :
    HasNaN.isNaN (xs.foldl fminEntry x) = false ∧
      ∀ z ∈ x :: xs, HasNaN.isNaN z = false → xs.foldl fminEntry x ≤ z := by
  induction xs generalizing x with
  | nil =>
    have hx : HasNaN.isNaN x = false := by simpa using h
    refine ⟨hx, fun z hz _ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    exact LawfulNaNOrder.le_refl ((LawfulHasNaN.beq_self_iff _).2 hx)
  | cons y ys ih =>
    rw [List.foldl_cons]
    cases hx : HasNaN.isNaN x
    · have hx' := (LawfulHasNaN.beq_self_iff x).2 hx
      have hxy : HasNaN.isNaN (fminEntry x y) = false ∧ fminEntry x y ≤ x ∧
          (HasNaN.isNaN y = false → fminEntry x y ≤ y) := by
        unfold fminEntry
        by_cases hxy : x ≤ y
        · simp only [hxy, decide_true, Bool.true_or, ↓reduceIte]
          exact ⟨hx, LawfulNaNOrder.le_refl hx', fun _ => trivial⟩
        · cases hy : HasNaN.isNaN y
          · have hy' := (LawfulHasNaN.beq_self_iff y).2 hy
            simp only [hxy, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hy, (LawfulNaNOrder.le_total hx' hy').resolve_left hxy,
              fun _ => LawfulNaNOrder.le_refl hy'⟩
          · simp only [hxy, decide_false, Bool.or_true, ↓reduceIte]
            exact ⟨hx, LawfulNaNOrder.le_refl hx', fun h => absurd h (by simp)⟩
      obtain ⟨hR, hle⟩ := ih ⟨_, List.mem_cons_self, hxy.1⟩
      refine ⟨hR, fun z hz hzn => ?_⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact LawfulNaNOrder.le_trans (hle _ List.mem_cons_self hxy.1) hxy.2.1
      · exact LawfulNaNOrder.le_trans (hle _ List.mem_cons_self hxy.1) (hxy.2.2 hzn)
      · exact hle z (List.mem_cons_of_mem _ hz) hzn
    · cases hy : HasNaN.isNaN y
      · have hxn := (LawfulHasNaN.beq_self_eq_false_iff x).2 hx
        have e : fminEntry x y = y := by
          simp [fminEntry, LawfulNaNOrder.not_le_of_nan_left (y := y) hxn, hy]
        rw [e]
        obtain ⟨hR, hle⟩ := ih ⟨_, List.mem_cons_self, hy⟩
        refine ⟨hR, fun z hz hzn => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · rw [hx] at hzn; cases hzn
        · exact hle _ List.mem_cons_self hzn
        · exact hle z (List.mem_cons_of_mem _ hz) hzn
      · have e : fminEntry x y = x := by simp [fminEntry, hy]
        rw [e]
        have h' : ∃ z ∈ x :: ys, HasNaN.isNaN z = false := by
          obtain ⟨z, hz, hzn⟩ := h
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · rw [hx] at hzn; cases hzn
          · rw [hy] at hzn; cases hzn
          · exact ⟨z, List.mem_cons_of_mem _ hz, hzn⟩
        obtain ⟨hR, hle⟩ := ih h'
        refine ⟨hR, fun z hz hzn => ?_⟩
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · rw [hx] at hzn; cases hzn
        · rw [hy] at hzn; cases hzn
        · exact hle z (List.mem_cons_of_mem _ hz) hzn

end Fmax

namespace NDArray

variable {α : Type} [Storage α]

theorem nanmax?_eq [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.nanmax? axis keepdims = a.reduceFoldFirstNonempty? fmaxEntry default axis keepdims := by
  rfl

theorem nanmin?_eq [LE α] [DecidableLE α] [HasNaN α] [Inhabited α] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.nanmin? axis keepdims = a.reduceFoldFirstNonempty? fminEntry default axis keepdims := by
  rfl

section NanMaxMin

variable [LE α] [DecidableLE α] [HasNaN α] [Inhabited α]

/-- `nanmax?` succeeds exactly when the axes are valid and the fibers are not empty. -/
theorem isSome_nanmax? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.nanmax? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceFoldFirstNonempty? _ _ a axis keepdims

/-- The shape of the result of `nanmax?`: the shape of `a` without the reduced axes, or with axes of
length `1` in their place with `keepdims`. -/
theorem shape_nanmax? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.nanmax? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [(eq_reduce_of_reduceFoldFirstNonempty? hr h).2, shape_reduce]

/-- The entry of `nanmax?` at `j` folds the entries of the fiber of `j` with NumPy's `fmax`
(`fmaxEntry`), in row-major order, from the first one. -/
theorem getElem_nanmax? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.nanmax? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = foldFirstList fmaxEntry default (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmax? hr h ▸ hj))).toList := by
  rw [getElem_of_eq (eq_reduce_of_reduceFoldFirstNonempty? hr h).2, getElem_reduce,
    foldFirst_eq_foldFirstList]

/-- The entry of `nanmax?` at `j` is an entry of the fiber of `j`. -/
theorem getElem_nanmax?_mem {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.nanmax? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmax? hr h ▸ hj))).toList := by
  rw [getElem_nanmax? hr h]
  exact foldFirstList_mem _ fmaxEntry_eq_or _
    (toList_fiber_ne_nil _ _ _ _ _ (eq_reduce_of_reduceFoldFirstNonempty? hr h).1)

/-- When the fiber of `j` has only NaNs, the entry of `nanmax?` at `j` is NaN. -/
theorem isNaN_getElem_nanmax? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.nanmax? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmax? hr h ▸ hj))).toList, HasNaN.isNaN x = true) :
    HasNaN.isNaN r[j] = true :=
  hnan _ (getElem_nanmax?_mem hr h j hj)

/-- When the fiber of `j` has a number that is not NaN, the entry of `nanmax?` at `j` is the maximum of
the numbers of the fiber, NaNs ignored: it is a number, `≥` every number of the fiber, and with
`getElem_nanmax?_mem` an entry of the fiber. -/
theorem getElem_nanmax?_of_exists [LT α] [BEq α] [LawfulNaNOrder α] [LawfulHasNaN α]
    {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.nanmax? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∃ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmax? hr h ▸ hj))).toList, HasNaN.isNaN x = false) :
    HasNaN.isNaN r[j] = false ∧
      ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_nanmax? hr h ▸ hj))).toList, HasNaN.isNaN x = false →
        x ≤ r[j] := by
  rw [getElem_nanmax? hr h]
  revert hnan
  generalize (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
    (inBounds_reduceKept (shape_nanmax? hr h ▸ hj))).toList = l
  intro hnan
  cases l with
  | nil => simp at hnan
  | cons x xs => exact foldl_fmaxEntry hnan

/-- `nanmax?` of all the entries of a nonempty array, without `keepdims`: the 0-dimensional array of
their fold with `fmaxEntry` in row-major order. -/
theorem nanmax?_none (a : NDArray α) (ha : a.shape.size ≠ 0) :
    a.nanmax? none false = some (scalar (foldFirstList fmaxEntry default a.toList)) := by
  rw [nanmax?_eq a none false, reduceFoldFirstNonempty?_eq _ _ a (axisMask_none a.ndim)
    (by rw [reducedShape_replicate_ndim]; exact ha), reduce_all, foldFirst_eq_foldFirstList]

/-- `nanmin?` succeeds exactly when the axes are valid and the fibers are not empty. -/
theorem isSome_nanmin? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.nanmin? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 :=
  isSome_reduceFoldFirstNonempty? _ _ a axis keepdims

/-- The shape of the result of `nanmin?`: the shape of `a` without the reduced axes, or with axes of
length `1` in their place with `keepdims`. -/
theorem shape_nanmin? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.nanmin? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [(eq_reduce_of_reduceFoldFirstNonempty? hr h).2, shape_reduce]

/-- The entry of `nanmin?` at `j` folds the entries of the fiber of `j` with NumPy's `fmin`
(`fminEntry`), in row-major order, from the first one. -/
theorem getElem_nanmin? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.nanmin? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = foldFirstList fminEntry default (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmin? hr h ▸ hj))).toList := by
  rw [getElem_of_eq (eq_reduce_of_reduceFoldFirstNonempty? hr h).2, getElem_reduce,
    foldFirst_eq_foldFirstList]

/-- The entry of `nanmin?` at `j` is an entry of the fiber of `j`. -/
theorem getElem_nanmin?_mem {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.nanmin? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmin? hr h ▸ hj))).toList := by
  rw [getElem_nanmin? hr h]
  exact foldFirstList_mem _ fminEntry_eq_or _
    (toList_fiber_ne_nil _ _ _ _ _ (eq_reduce_of_reduceFoldFirstNonempty? hr h).1)

/-- When the fiber of `j` has only NaNs, the entry of `nanmin?` at `j` is NaN. -/
theorem isNaN_getElem_nanmin? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.nanmin? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmin? hr h ▸ hj))).toList, HasNaN.isNaN x = true) :
    HasNaN.isNaN r[j] = true :=
  hnan _ (getElem_nanmin?_mem hr h j hj)

/-- When the fiber of `j` has a number that is not NaN, the entry of `nanmin?` at `j` is the minimum of
the numbers of the fiber, NaNs ignored: it is a number, `≤` every number of the fiber, and with
`getElem_nanmin?_mem` an entry of the fiber. -/
theorem getElem_nanmin?_of_exists [LT α] [BEq α] [LawfulNaNOrder α] [LawfulHasNaN α]
    {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.nanmin? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape)
    (hnan : ∃ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmin? hr h ▸ hj))).toList, HasNaN.isNaN x = false) :
    HasNaN.isNaN r[j] = false ∧
      ∀ x ∈ (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_nanmin? hr h ▸ hj))).toList, HasNaN.isNaN x = false →
        r[j] ≤ x := by
  rw [getElem_nanmin? hr h]
  revert hnan
  generalize (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
    (inBounds_reduceKept (shape_nanmin? hr h ▸ hj))).toList = l
  intro hnan
  cases l with
  | nil => simp at hnan
  | cons x xs => exact foldl_fminEntry hnan

/-- `nanmin?` of all the entries of a nonempty array, without `keepdims`: the 0-dimensional array of
their fold with `fminEntry` in row-major order. -/
theorem nanmin?_none (a : NDArray α) (ha : a.shape.size ≠ 0) :
    a.nanmin? none false = some (scalar (foldFirstList fminEntry default a.toList)) := by
  rw [nanmin?_eq a none false, reduceFoldFirstNonempty?_eq _ _ a (axisMask_none a.ndim)
    (by rw [reducedShape_replicate_ndim]; exact ha), reduce_all, foldFirst_eq_foldFirstList]

end NanMaxMin

/-- `nanargmax?` fails on a fiber of NaNs. -/
theorem nanargmax?_eq_none [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = true) :
    a.nanargmax? axis keepdims = none := by
  simp [nanargmax?, h]

/-- Without a fiber of NaNs, `nanargmax?` is `argmax?` with the NaNs replaced by `-∞`. -/
theorem nanargmax?_eq [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = false) :
    a.nanargmax? axis keepdims = (a.map (NanTo.nanTo (-(1 / 0)))).argmax? axis keepdims := by
  simp [nanargmax?, h]

theorem nanargmin?_eq_none [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = true) :
    a.nanargmin? axis keepdims = none := by
  simp [nanargmin?, h]

theorem nanargmin?_eq [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α] (a : NDArray α)
    (axis : Option Int) (keepdims : Bool) (h : a.hasAllNaNFiber axis = false) :
    a.nanargmin? axis keepdims = (a.map (NanTo.nanTo (1 / 0))).argmin? axis keepdims := by
  simp [nanargmin?, h]


/-! ### Positions of the maximum and of the minimum, NaNs ignored -/

/-- The list of entries of `a.map f` is the list of entries of `a`, mapped by `f`. -/
theorem toList_map {β : Type} [Storage β] (f : α → β) (a : NDArray α) :
    (a.map f).toList = a.toList.map f := by
  simp [toList]

/-- An element is in the list of entries of `a` exactly when it is the entry at a multi-index. -/
theorem mem_toList_iff (a : NDArray α) (x : α) :
    x ∈ a.toList ↔ ∃ (j : List Nat) (hj : InBounds j a.shape), a[j] = x := by
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    have hk' : k < a.toArray.size := by simpa [toList] using hk
    refine ⟨Shape.unflattenIndex a.shape k, Shape.inBounds_unflattenIndex (by simpa using hk'), ?_⟩
    simp only [toList, Array.getElem_toList]
    rw [getElem_toArray a k hk']
  · rintro ⟨j, hj, rfl⟩
    rw [getElem_eq_toArray]
    exact Array.getElem_mem_toList _

/-- For arrays with axes, the mask of `argmax` is that of a reduction along the axis. -/
theorem argAxisMask_of_ndim_ne_zero {n : Nat} (hn : n ≠ 0) (axis : Option Int) :
    argAxisMask n axis = axisMask n (axis.map ([·])) := by
  unfold argAxisMask
  cases axis <;> simp [hn]

/-- For a valid axis and nonempty fibers, `hasAllNaNFiber` is true exactly when some fiber has only
NaNs. -/
theorem hasAllNaNFiber_iff [HasNaN α] (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0) :
    a.hasAllNaNFiber axis = true ↔ ∃ (k : List Nat) (hk : InBounds k (keptShape m a.shape)),
      ∀ x ∈ (a.fiber m (length_argAxisMask h) k hk).toList, HasNaN.isNaN x = true := by
  unfold hasAllNaNFiber
  by_cases h0 : a.ndim = 0
  · simp only [h0, ↓reduceIte, List.all_eq_true]
    have hm0 : m = [] := List.eq_nil_of_length_eq_zero ((length_argAxisMask h).trans h0)
    subst hm0
    have hk0 : InBounds [] (keptShape [] a.shape) := by simp [keptShape]
    constructor
    · intro hall
      refine ⟨[], hk0, ?_⟩
      rw [fiber_all_true a [] (length_argAxisMask h) rfl hk0]
      exact hall
    · rintro ⟨k, hk, hall⟩
      have hk' : k = [] := by
        have := hk.length_eq
        simpa [keptShape] using this
      subst hk'
      rw [fiber_all_true a [] (length_argAxisMask h) rfl hk] at hall
      exact hall
  · have hax : axisMask a.ndim (axis.map ([·])) = some m := by
      rw [← argAxisMask_of_ndim_ne_zero h0]; exact h
    simp only [h0, ↓reduceIte]
    rw [reduceNonempty?_eq _ a hax hm false]
    simp only [List.any_eq_true, id_eq, exists_eq_right]
    constructor
    · intro hx
      obtain ⟨j, hj, hjt⟩ := (mem_toList_iff _ _).1 hx
      rw [getElem_reduce, List.all_eq_true] at hjt
      exact ⟨_, _, hjt⟩
    · rintro ⟨k, hk, hall⟩
      have hk' : InBounds k (a.reduce (fun f => f.toList.all HasNaN.isNaN) m
          (length_axisMask hax) false).shape := by
        simpa [reduceShape] using hk
      refine (mem_toList_iff _ _).2 ⟨k, hk', ?_⟩
      rw [getElem_reduce, List.all_eq_true]
      exact hall

section NanArg

variable [LT α] [DecidableLT α] [BEq α] [HasNaN α] [NanTo α]

/-- With a valid axis and nonempty fibers, `nanargmax?` fails exactly when some fiber has only NaNs,
as in NumPy. -/
theorem nanargmax?_eq_none_iff (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.nanargmax? axis keepdims = none ↔ ∃ (k : List Nat) (hk : InBounds k (keptShape m a.shape)),
      ∀ x ∈ (a.fiber m (length_argAxisMask h) k hk).toList, HasNaN.isNaN x = true := by
  rw [← hasAllNaNFiber_iff a h hm]
  cases hf : a.hasAllNaNFiber axis
  · rw [nanargmax?_eq a axis keepdims hf]
    have : ((a.map (NanTo.nanTo (-(1 / 0)))).argmax? axis keepdims).isSome :=
      (isSome_argmax? _ axis keepdims).2 ⟨m, h, hm⟩
    simp only [Bool.false_eq_true, iff_false]
    intro h'
    rw [h'] at this
    cases this
  · simp [nanargmax?_eq_none a axis keepdims hf]

/-- With a valid axis and nonempty fibers, `nanargmin?` fails exactly when some fiber has only NaNs,
as in NumPy. -/
theorem nanargmin?_eq_none_iff (a : NDArray α) {axis : Option Int} {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (hm : (reducedShape m a.shape).size ≠ 0)
    (keepdims : Bool) :
    a.nanargmin? axis keepdims = none ↔ ∃ (k : List Nat) (hk : InBounds k (keptShape m a.shape)),
      ∀ x ∈ (a.fiber m (length_argAxisMask h) k hk).toList, HasNaN.isNaN x = true := by
  rw [← hasAllNaNFiber_iff a h hm]
  cases hf : a.hasAllNaNFiber axis
  · rw [nanargmin?_eq a axis keepdims hf]
    have : ((a.map (NanTo.nanTo (1 / 0))).argmin? axis keepdims).isSome :=
      (isSome_argmin? _ axis keepdims).2 ⟨m, h, hm⟩
    simp only [Bool.false_eq_true, iff_false]
    intro h'
    rw [h'] at this
    cases this
  · simp [nanargmin?_eq_none a axis keepdims hf]

/-- When `nanargmax?` succeeds, it is `argmax?` of the array whose NaNs are replaced by `-∞`. -/
theorem argmax?_of_nanargmax? {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmax? axis keepdims = some r) :
    (a.map (NanTo.nanTo (-(1 / 0)))).argmax? axis keepdims = some r := by
  cases hf : a.hasAllNaNFiber axis
  · rwa [nanargmax?_eq a axis keepdims hf] at hr
  · rw [nanargmax?_eq_none a axis keepdims hf] at hr; cases hr

/-- When `nanargmin?` succeeds, it is `argmin?` of the array whose NaNs are replaced by `+∞`. -/
theorem argmin?_of_nanargmin? {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmin? axis keepdims = some r) :
    (a.map (NanTo.nanTo (1 / 0))).argmin? axis keepdims = some r := by
  cases hf : a.hasAllNaNFiber axis
  · rwa [nanargmin?_eq a axis keepdims hf] at hr
  · rw [nanargmin?_eq_none a axis keepdims hf] at hr; cases hr

/-- The shape of the result of `nanargmax?`, as for `argmax?`. -/
theorem shape_nanargmax? {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmax? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) : r.shape = reduceShape m a.shape keepdims :=
  shape_argmax? (argmax?_of_nanargmax? hr) h

/-- The shape of the result of `nanargmin?`, as for `argmin?`. -/
theorem shape_nanargmin? {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmin? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) : r.shape = reduceShape m a.shape keepdims :=
  shape_argmin? (argmin?_of_nanargmin? hr) h

/-- The entry of `nanargmax?` at `j` is the position of `argmax` in the fiber of `j` whose NaNs are
replaced by `-∞`. -/
theorem getElem_nanargmax? {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmax? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = argBestList Scalar.argmaxBetter ((a.fiber m (length_argAxisMask h)
      (reduceKept m keepdims j) (inBounds_reduceKept (shape_nanargmax? hr h ▸ hj))).toList.map
      (NanTo.nanTo (-(1 / 0)))) := by
  rw [getElem_argmax? (argmax?_of_nanargmax? hr) (m := m) h j hj, ← toList_map]
  exact congrArg (fun f : NDArray α => argBestList _ f.toList) (fiber_map _ a m _ _ _)

/-- The entry of `nanargmin?` at `j` is the position of `argmin` in the fiber of `j` whose NaNs are
replaced by `+∞`. -/
theorem getElem_nanargmin? {a : NDArray α} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmin? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = argBestList Scalar.argminBetter ((a.fiber m (length_argAxisMask h)
      (reduceKept m keepdims j) (inBounds_reduceKept (shape_nanargmin? hr h ▸ hj))).toList.map
      (NanTo.nanTo (1 / 0))) := by
  rw [getElem_argmin? (argmin?_of_nanargmin? hr) (m := m) h j hj, ← toList_map]
  exact congrArg (fun f : NDArray α => argBestList _ f.toList) (fiber_map _ a m _ _ _)

end NanArg

/-! ### NumPy's `nanargmax` and `nanargmin` on floats -/

section NanArgFloat

/-- `p` is the first position of a maximum of the numbers of `l` (its elements that are not NaN):
`l[p]` is a number, `≥` every number of `l`, and every element before position `p` is NaN or
`< l[p]`. -/
@[expose] def IsFirstNanMax {β : Type} [LE β] [LT β] [HasNaN β] (l : List β) (p : Nat) : Prop :=
  ∃ hp : p < l.length, HasNaN.isNaN l[p] = false ∧
    (∀ x ∈ l, HasNaN.isNaN x = false → x ≤ l[p]) ∧
    ∀ i (hi : i < p), HasNaN.isNaN (l[i]'(Nat.lt_trans hi hp)) = true ∨
      l[i]'(Nat.lt_trans hi hp) < l[p]

/-- `p` is the first position of a minimum of the numbers of `l` (its elements that are not NaN):
`l[p]` is a number, `≤` every number of `l`, and every element before position `p` is NaN or
`> l[p]`. -/
@[expose] def IsFirstNanMin {β : Type} [LE β] [LT β] [HasNaN β] (l : List β) (p : Nat) : Prop :=
  ∃ hp : p < l.length, HasNaN.isNaN l[p] = false ∧
    (∀ x ∈ l, HasNaN.isNaN x = false → l[p] ≤ x) ∧
    ∀ i (hi : i < p), HasNaN.isNaN (l[i]'(Nat.lt_trans hi hp)) = true ∨
      l[p] < l[i]'(Nat.lt_trans hi hp)

/-- NumPy's `nanargmax` of a list of floats with a number above `-∞`: `argmax` of the list whose NaNs
are replaced by `-∞` is the first position of a maximum of the numbers of the list. (When the
numbers of the list are all `-∞`, the first NaN or `-∞` wins, as in NumPy.) -/
theorem isFirstNanMax_argBestList_float {l : List Float} (h : ∃ x ∈ l, -(1 / 0) < x) :
    IsFirstNanMax l (argBestList Scalar.argmaxBetter (l.map (NanTo.nanTo (-(1 / 0))))) := by
  have hinf : (-(1 / 0) : Float).isNaN = false := by decide
  have hg : ∀ x : Float, NanTo.nanTo (-(1 / 0)) x = if x.isNaN then -(1 / 0) else x :=
    fun _ => rfl
  have hl' : l.map (NanTo.nanTo (-(1 / 0))) ≠ [] := by
    obtain ⟨x, hx, _⟩ := h
    intro h'
    rw [List.map_eq_nil_iff] at h'
    subst h'
    simp at hx
  have hnan : ∀ y ∈ l.map (NanTo.nanTo (-(1 / 0))), (y == y) = true := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
    rw [hg, Float.beq_self_eq_not_isNaN]
    split <;> simp_all
  obtain ⟨hp', hmax, hfirst⟩ := isFirstMax_argBestList_argmaxBetter hl' hnan
  generalize argBestList Scalar.argmaxBetter (l.map (NanTo.nanTo (-(1 / 0)))) = p at hp' hmax hfirst
  have hp : p < l.length := by simpa using hp'
  simp only [List.getElem_map, hg] at hmax hfirst
  obtain ⟨x, hx, hxinf⟩ := h
  have hxn : x.isNaN = false := by
    cases hc : x.isNaN
    · rfl
    · exact absurd hxinf (Float.not_lt_of_isNaN_right _ hc)
  have hpn : l[p].isNaN = false := by
    cases hc : l[p].isNaN
    · rfl
    · have hle := hmax x (List.mem_map.2 ⟨x, hx, by rw [hg]; simp [hxn]⟩)
      simp only [hc, ↓reduceIte] at hle
      exact absurd (LawfulNaNOrder.lt_of_lt_of_le hxinf hle) (LawfulNaNOrder.lt_irrefl _)
  simp only [hpn, Bool.false_eq_true, ↓reduceIte] at hmax hfirst
  refine ⟨hp, hpn, fun y hy hyn => ?_, fun i hi => ?_⟩
  · have := hmax y (List.mem_map.2 ⟨y, hy, by rw [hg]; simp [HasNaN.isNaN] at hyn; simp [hyn]⟩)
    exact this
  · have := hfirst i hi
    cases hc : l[i].isNaN
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at this
      exact .inr this
    · exact .inl hc

/-- NumPy's `nanargmin` of a list of floats with a number below `+∞`: `argmin` of the list whose NaNs
are replaced by `+∞` is the first position of a minimum of the numbers of the list. -/
theorem isFirstNanMin_argBestList_float {l : List Float} (h : ∃ x ∈ l, x < 1 / 0) :
    IsFirstNanMin l (argBestList Scalar.argminBetter (l.map (NanTo.nanTo (1 / 0)))) := by
  have hinf : (1 / 0 : Float).isNaN = false := by decide
  have hg : ∀ x : Float, NanTo.nanTo (1 / 0) x = if x.isNaN then 1 / 0 else x :=
    fun _ => rfl
  have hl' : l.map (NanTo.nanTo (1 / 0)) ≠ [] := by
    obtain ⟨x, hx, _⟩ := h
    intro h'
    rw [List.map_eq_nil_iff] at h'
    subst h'
    simp at hx
  have hnan : ∀ y ∈ l.map (NanTo.nanTo (1 / 0)), (y == y) = true := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy
    rw [hg, Float.beq_self_eq_not_isNaN]
    split <;> simp_all
  obtain ⟨hp', hmin, hfirst⟩ := isFirstMin_argBestList_argminBetter hl' hnan
  generalize argBestList Scalar.argminBetter (l.map (NanTo.nanTo (1 / 0))) = p at hp' hmin hfirst
  have hp : p < l.length := by simpa using hp'
  simp only [List.getElem_map, hg] at hmin hfirst
  obtain ⟨x, hx, hxinf⟩ := h
  have hxn : x.isNaN = false := by
    cases hc : x.isNaN
    · rfl
    · exact absurd hxinf (Float.not_lt_of_isNaN_left _ hc)
  have hpn : l[p].isNaN = false := by
    cases hc : l[p].isNaN
    · rfl
    · have hle := hmin x (List.mem_map.2 ⟨x, hx, by rw [hg]; simp [hxn]⟩)
      simp only [hc, ↓reduceIte] at hle
      exact absurd (LawfulNaNOrder.lt_of_le_of_lt hle hxinf) (LawfulNaNOrder.lt_irrefl _)
  simp only [hpn, Bool.false_eq_true, ↓reduceIte] at hmin hfirst
  refine ⟨hp, hpn, fun y hy hyn => ?_, fun i hi => ?_⟩
  · have := hmin y (List.mem_map.2 ⟨y, hy, by rw [hg]; simp [HasNaN.isNaN] at hyn; simp [hyn]⟩)
    exact this
  · have := hfirst i hi
    cases hc : l[i].isNaN
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at this
      exact .inr this
    · exact .inl hc

/-- In a fiber of floats with a number above `-∞`, the entry of `nanargmax?` is the first position of
a maximum of the numbers of the fiber, NaNs ignored. -/
theorem isFirstNanMax_getElem_nanargmax? {a : NDArray Float} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmax? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hinf : ∃ x ∈ (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanargmax? hr h ▸ hj))).toList, -(1 / 0) < x) :
    IsFirstNanMax (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanargmax? hr h ▸ hj))).toList r[j] := by
  rw [getElem_nanargmax? hr h]
  exact isFirstNanMax_argBestList_float hinf

/-- In a fiber of floats with a number below `+∞`, the entry of `nanargmin?` is the first position of
a minimum of the numbers of the fiber, NaNs ignored. -/
theorem isFirstNanMin_getElem_nanargmin? {a : NDArray Float} {axis : Option Int} {keepdims : Bool}
    {r : NDArray Nat} (hr : a.nanargmin? axis keepdims = some r) {m : List Bool}
    (h : argAxisMask a.ndim axis = some m) (j : List Nat) (hj : InBounds j r.shape)
    (hinf : ∃ x ∈ (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanargmin? hr h ▸ hj))).toList, x < 1 / 0) :
    IsFirstNanMin (a.fiber m (length_argAxisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanargmin? hr h ▸ hj))).toList r[j] := by
  rw [getElem_nanargmin? hr h]
  exact isFirstNanMin_argBestList_float hinf

end NanArgFloat

theorem nanmean?_eq {β : Type} [Storage β] [NanMeanOps α β] (a : NDArray α)
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m) :
    a.nanmean? axis keepdims = some (a.reduce (fun f => NanMeanOps.meanOf f.toList) m
      (length_axisMask h) keepdims) := by
  unfold nanmean?
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i m' h'
    have : m' = m := by rw [h] at h'; exact (Option.some.inj h').symm
    subst this
    rfl

/-- The shape of the result of `nanmean?`: the shape of `a` without the reduced axes, or with axes of
length `1` in their place with `keepdims`. -/
theorem shape_nanmean? {β : Type} [Storage β] [NanMeanOps α β] (a : NDArray α)
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m)
    {r : NDArray β} (hr : a.nanmean? axis keepdims = some r) :
    r.shape = reduceShape m a.shape keepdims := by
  rw [nanmean?_eq a h] at hr
  rw [← Option.some.inj hr, shape_reduce]

/-- The entry of `nanmean?` at `j` is NumPy's `nanmean` of the entries of the fiber of `j`, in
row-major order (`NanMeanOps.meanOf`: for floats, the sum of the entries that are not NaN, from `0`
in order, divided by their number). -/
theorem getElem_nanmean? {β : Type} [Storage β] [NanMeanOps α β] (a : NDArray α)
    {axis : Option (List Int)} {keepdims : Bool} {m : List Bool} (h : axisMask a.ndim axis = some m)
    {r : NDArray β} (hr : a.nanmean? axis keepdims = some r) (j : List Nat)
    (hj : InBounds j r.shape) :
    r[j] = NanMeanOps.meanOf (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_nanmean? a h hr ▸ hj))).toList := by
  rw [nanmean?_eq a h] at hr
  rw [getElem_of_eq (Option.some.inj hr).symm, getElem_reduce]

/-- `ptp` is the maximum minus the minimum. -/
theorem ptp?_eq [LT α] [DecidableLT α] [BEq α] [Inhabited α] [Sub α] (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.ptp? axis keepdims = (a.max? axis keepdims).bind fun mx =>
      (a.min? axis keepdims).bind fun mn => zipWith? (· - ·) mx mn := by
  rfl

section Ptp

variable [LT α] [DecidableLT α] [BEq α] [Inhabited α] [Sub α]

/-- `ptp?` succeeds exactly when `max?` does: when the axes are valid and the fibers are not empty. -/
theorem isSome_ptp? (a : NDArray α) (axis : Option (List Int)) (keepdims : Bool) :
    (a.ptp? axis keepdims).isSome ↔
      ∃ m, axisMask a.ndim axis = some m ∧ (reducedShape m a.shape).size ≠ 0 := by
  rw [← isSome_max? a axis keepdims, ptp?_eq]
  constructor
  · intro hs
    cases hmx : a.max? axis keepdims with
    | none => rw [hmx] at hs; cases hs
    | some _ => rfl
  · intro hs
    obtain ⟨mx, hmx⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨m, h, hm⟩ := (isSome_max? a axis keepdims).1 hs
    obtain ⟨mn, hmn⟩ := Option.isSome_iff_exists.1 ((isSome_min? a axis keepdims).2 ⟨m, h, hm⟩)
    have hs' : mx.shape = mn.shape := by rw [shape_max? hmx h, shape_min? hmn h]
    simp [hmx, hmn, zipWith?_eq _ mx mn (broadcastShapes_of_eq hs')]

/-- When `ptp?` succeeds, `max?` and `min?` succeed, and `ptp?` subtracts their results entrywise. -/
theorem exists_of_ptp? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool}
    {r : NDArray α} (hr : a.ptp? axis keepdims = some r) {m : List Bool}
    (h : axisMask a.ndim axis = some m) :
    ∃ mx mn, a.max? axis keepdims = some mx ∧ a.min? axis keepdims = some mn ∧
      ∃ hs : mx.shape = mn.shape, r = zipWith (· - ·) mx mn mn.shape (broadcastShapes_of_eq hs) := by
  rw [ptp?_eq] at hr
  cases hmx : a.max? axis keepdims with
  | none => rw [hmx] at hr; cases hr
  | some mx =>
    cases hmn : a.min? axis keepdims with
    | none => rw [hmx, hmn] at hr; cases hr
    | some mn =>
      have hs : mx.shape = mn.shape := by rw [shape_max? hmx h, shape_min? hmn h]
      rw [hmx, hmn] at hr
      simp only [Option.bind_some, zipWith?_eq _ mx mn (broadcastShapes_of_eq hs)] at hr
      exact ⟨mx, mn, rfl, rfl, hs, (Option.some.inj hr).symm⟩

/-- The shape of the result of `ptp?`: the shape of `a` without the reduced axes, or with axes of
length `1` in their place with `keepdims`. -/
theorem shape_ptp? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.ptp? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m) :
    r.shape = reduceShape m a.shape keepdims := by
  obtain ⟨mx, mn, -, hmn, hs, rfl⟩ := exists_of_ptp? hr h
  rw [shape_zipWith, shape_min? hmn h]

/-- The entry of `ptp?` at `j` is the maximum minus the minimum of the fiber of `j`: the folds of the
fiber in row-major order with `Scalar.maximum` and with `Scalar.minimum`, which are the entries of
`max?` and `min?` (`getElem_max?_mem`, `le_getElem_max?`, `getElem_max?_nan`, …). -/
theorem getElem_ptp? {a : NDArray α} {axis : Option (List Int)} {keepdims : Bool} {r : NDArray α}
    (hr : a.ptp? axis keepdims = some r) {m : List Bool} (h : axisMask a.ndim axis = some m)
    (j : List Nat) (hj : InBounds j r.shape) :
    r[j] = foldFirstList Scalar.maximum default (a.fiber m (length_axisMask h)
        (reduceKept m keepdims j) (inBounds_reduceKept (shape_ptp? hr h ▸ hj))).toList -
      foldFirstList Scalar.minimum default (a.fiber m (length_axisMask h)
        (reduceKept m keepdims j) (inBounds_reduceKept (shape_ptp? hr h ▸ hj))).toList := by
  obtain ⟨mx, mn, hmx, hmn, hs, rfl⟩ := exists_of_ptp? hr h
  have hjn : InBounds j mn.shape := by rwa [shape_zipWith] at hj
  have hjx : InBounds j mx.shape := hs ▸ hjn
  rw [getElem_zipWith]
  rw [getElem_congr (broadcastIndex_self hjx) _, getElem_congr (broadcastIndex_self hjn) _,
    getElem_max? hmx h j hjx, getElem_min? hmn h j hjn]

end Ptp

end NDArray

namespace AnyNDArray

theorem nansum?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) : a.nansum? axis keepdims dtype = (a.replaceNaN 0).sum? axis keepdims dtype :=
  by rfl

theorem nanprod?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) :
    a.nanprod? axis keepdims dtype = (a.replaceNaN 1).prod? axis keepdims dtype := by
  rfl

theorem nancumsum?_none (a : AnyNDArray) (dtype : Option DType) :
    a.nancumsum? none dtype = (a.replaceNaN 0).flatten.cumulativeSum? (some 0) false dtype := by
  rfl

theorem nancumsum?_some (a : AnyNDArray) (k : Int) (dtype : Option DType) :
    a.nancumsum? (some k) dtype = (a.replaceNaN 0).cumulativeSum? (some k) false dtype := by
  rfl

/-- Without an axis, `nancumprod?` is the cumulative product of the flattened array with its NaNs
replaced by `1`. -/
theorem nancumprod?_none (a : AnyNDArray) (dtype : Option DType) :
    a.nancumprod? none dtype = (a.replaceNaN 1).flatten.cumulativeProd? (some 0) false dtype := by
  rfl

/-- Along an axis, `nancumprod?` is the cumulative product of the array with its NaNs replaced by
`1`. -/
theorem nancumprod?_some (a : AnyNDArray) (k : Int) (dtype : Option DType) :
    a.nancumprod? (some k) dtype = (a.replaceNaN 1).cumulativeProd? (some k) false dtype := by
  rfl

/-- Arrays of integers and booleans have no NaN to replace. -/
theorem replaceNaN_of_not_inexact (a : AnyNDArray) (v : Float)
    (h : a.dtype ≠ .float32 ∧ a.dtype ≠ .float64 ∧ a.dtype ≠ .complex64 ∧ a.dtype ≠ .complex128) :
    a.replaceNaN v = a := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> simp_all [replaceNaN]

end AnyNDArray

end Numeric
