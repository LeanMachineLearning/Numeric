/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyReduce
import all Numeric.AnyReduce
public import Numeric.Properties.AnyArith
public import Numeric.Properties.NDArray.Statistics
import all Numeric.Cast
import all Numeric.AnyArith
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Statistics

/-!
# Properties of `Numeric.AnyReduce`

The theorems about the definitions of `Numeric.AnyReduce`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.AnyReduce`.
-/

public section

namespace Numeric

/-! ### Typed arrays -/

namespace NDArray

variable {α : Type} [Storage α] (β : Type) [Storage β] [AsType α β]

/-- `sumAs β` is the sum of the entries cast to `β` when the runs that NumPy sums pairwise have
at most `bufferSize` entries. -/
theorem sumAs_eq_sum_astype [Add β] [Zero β] [PairwiseSumOps β] (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (hL : runLength m a.shape ≤ bufferSize) (keepdims : Bool) :
    a.sumAs β axis keepdims = (a.astype β).sum axis keepdims :=
  sumMap_eq_sum_map _ a h hL keepdims

/-- `prodAs β` is the product of the entries cast to `β`. -/
theorem prodAs_eq_prod_astype [Mul β] [One β] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.prodAs β axis keepdims = (a.astype β).prod axis keepdims :=
  prodMap_eq_prod_map ..

theorem sumAs?_eq [Add β] [Zero β] [PairwiseSumOps β] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.sumAs? β axis keepdims = some (a.sumAs β axis keepdims) :=
  sumMap?_eq _ a h keepdims

theorem prodAs?_eq [Mul β] [One β] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.prodAs? β axis keepdims = some (a.prodAs β axis keepdims) :=
  prodMap?_eq _ a h keepdims

/-- `sumAs?` succeeds exactly when the axes are valid. -/
theorem isSome_sumAs? [Add β] [Zero β] [PairwiseSumOps β] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.sumAs? β axis keepdims).isSome = (axisMask a.ndim axis).isSome :=
  isSome_sumMap? ..

/-- `prodAs?` succeeds exactly when the axes are valid. -/
theorem isSome_prodAs? [Mul β] [One β] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.prodAs? β axis keepdims).isSome = (axisMask a.ndim axis).isSome :=
  isSome_prodMap? ..

theorem shape_sumAs [Add β] [Zero β] [PairwiseSumOps β] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.sumAs β axis keepdims).shape = reduceShape m a.shape keepdims :=
  shape_sumMap _ a h keepdims

/-- The entry of `sumAs β` at `j`: NumPy's sum with a cast of the entries of the fiber of `j`, each
cast to `β`: the runs of `runLength m a.shape` entries are summed pairwise in pieces of
`bufferSize` entries, and the sums are added in order to `0`. -/
theorem getElem_sumAs [Add β] [Zero β] [PairwiseSumOps β] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.sumAs β axis keepdims).shape) :
    (a.sumAs β axis keepdims)[j] = sumRuns (runLength m a.shape) bufferSize
      ((a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_sumAs β a h keepdims ▸ hj))).toList.map
        (AsType.cast : α → β)) :=
  getElem_sumMap _ a h keepdims j hj

theorem shape_prodAs [Mul β] [One β] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.prodAs β axis keepdims).shape = reduceShape m a.shape keepdims :=
  shape_prodMap _ a h keepdims

/-- The entry of `prodAs β` at `j`: the product in `β` of the entries of the fiber of `j`, each
cast to `β`, from `1` in row-major order. -/
theorem getElem_prodAs [Mul β] [One β] (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.prodAs β axis keepdims).shape) :
    (a.prodAs β axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_prodAs β a h keepdims ▸ hj))).toList.foldl
        (fun acc x => acc * (AsType.cast x : β)) 1 :=
  getElem_prodMap _ a h keepdims j hj

/-- `cumulativeSumAs β` is the cumulative sum of the entries cast to `β`. -/
theorem cumulativeSumAs_eq [Add β] [Zero β] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    a.cumulativeSumAs β k hk includeInitial =
      (a.astype β).cumulativeSum k (by simpa [ndim] using hk) includeInitial := by
  rfl

/-- `cumulativeProdAs β` is the cumulative product of the entries cast to `β`. -/
theorem cumulativeProdAs_eq [Mul β] [One β] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    a.cumulativeProdAs β k hk includeInitial =
      (a.astype β).cumulativeProd k (by simpa [ndim] using hk) includeInitial := by
  rfl

@[simp] theorem shape_cumulativeSumAs [Add β] [Zero β] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeSumAs β k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  shape_cumulativeSumMap ..

/-- The entry of `cumulativeSumAs β` at `j` is the sum in `β` of the entries, cast to `β`, of the
line through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), from the first one. -/
theorem getElem_cumulativeSumAs [Add β] [Zero β] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeSumAs β k hk includeInitial).shape) :
    (a.cumulativeSumAs β k hk includeInitial)[j] =
      foldFirstList (· + ·) 0
        (((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).map (AsType.cast : α → β)).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) :=
  getElem_cumulativeSumMap ..

@[simp] theorem shape_cumulativeProdAs [Mul β] [One β] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) :
    (a.cumulativeProdAs β k hk includeInitial).shape = cumulativeShape a.shape k hk includeInitial :=
  shape_cumulativeProdMap ..

/-- The entry of `cumulativeProdAs β` at `j` is the product in `β` of the entries, cast to `β`, of
the line through `j` along `k` up to `j[k]` (below `j[k]` with `includeInitial`), from the first
one. -/
theorem getElem_cumulativeProdAs [Mul β] [One β] (a : NDArray α) (k : Nat) (hk : k < a.ndim)
    (includeInitial : Bool) (j : List Nat)
    (hj : InBounds j (a.cumulativeProdAs β k hk includeInitial).shape) :
    (a.cumulativeProdAs β k hk includeInitial)[j] =
      foldFirstList (· * ·) 1
        (((a.line k hk (j.set k 0) (inBounds_set_zero_of_cumulativeShape (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj))).map (AsType.cast : α → β)).take
          (j[k]'(lt_length_of_inBounds_set hk (show InBounds j (cumulativeShape a.shape k hk includeInitial) by simpa using hj)) + if includeInitial then 0 else 1)) :=
  getElem_cumulativeProdMap ..

/-- On an array with an axis, `cumulativeSumAs?` succeeds exactly when the axis is valid, and is
then `cumulativeSumAs`. -/
theorem cumulativeSumAs?_eq [Add β] [Zero β] (a : NDArray α) {axis : Option Int} {k : Nat}
    (h : cumulativeAxis? a.ndim axis = some k) (hk : k < a.ndim) (includeInitial : Bool) :
    a.cumulativeSumAs? β axis includeInitial = some (a.cumulativeSumAs β k hk includeInitial) :=
  cumulativeSumMap?_eq _ a h hk includeInitial

/-- On an array with an axis, `cumulativeProdAs?` succeeds exactly when the axis is valid, and is
then `cumulativeProdAs`. -/
theorem cumulativeProdAs?_eq [Mul β] [One β] (a : NDArray α) {axis : Option Int} {k : Nat}
    (h : cumulativeAxis? a.ndim axis = some k) (hk : k < a.ndim) (includeInitial : Bool) :
    a.cumulativeProdAs? β axis includeInitial = some (a.cumulativeProdAs β k hk includeInitial) :=
  cumulativeProdMap?_eq _ a h hk includeInitial

/-- `cumulativeSumAs?` succeeds exactly when the axis is valid for the array, counted as a
1-dimensional array if it is 0-dimensional. -/
theorem isSome_cumulativeSumAs? [Add β] [Zero β] (a : NDArray α) (axis : Option Int)
    (includeInitial : Bool) :
    (a.cumulativeSumAs? β axis includeInitial).isSome =
      (cumulativeAxis? (Nat.max a.ndim 1) axis).isSome :=
  isSome_cumulative? (a := a.map AsType.cast) ..

/-- `cumulativeProdAs?` succeeds exactly when the axis is valid for the array, counted as a
1-dimensional array if it is 0-dimensional. -/
theorem isSome_cumulativeProdAs? [Mul β] [One β] (a : NDArray α) (axis : Option Int)
    (includeInitial : Bool) :
    (a.cumulativeProdAs? β axis includeInitial).isSome =
      (cumulativeAxis? (Nat.max a.ndim 1) axis).isSome :=
  isSome_cumulative? (a := a.map AsType.cast) ..

end NDArray

/-! ### Data types -/

namespace DType

/-- NumPy's default accumulation type is a safe cast of the data type. -/
theorem canCast_sumType (dt : DType) : canCast dt dt.sumType := by
  cases dt <;> decide

theorem castable_sumType (dt : DType) : castable dt dt.sumType :=
  castable_of_canCast (canCast_sumType dt)

theorem sumType_sumType (dt : DType) : dt.sumType.sumType = dt.sumType := by
  cases dt <;> rfl

end DType

/-! ### Arrays of any data type -/

namespace AnyNDArray

theorem okOr_eq_ok {dt : DType} {r : Option (NDArray dt.type)} {msg : String} {b : AnyNDArray}
    (h : okOr dt r msg = .ok b) : ∃ x, r = some x ∧ b = ⟨dt, x⟩ := by
  unfold okOr at h
  split at h
  · rename_i x
    cases h
    exact ⟨x, rfl, rfl⟩
  · cases h

/-- When the cast is allowed and the axes are valid, `reduceCast?` reduces the array of the cast
entries: each fiber folded with `op` from `init`, in row-major order (`getElem_reduceAxes`). -/
theorem reduceCast?_eq_ok {dt : DType} (op : dt.type → dt.type → dt.type) (init : dt.type)
    {a : AnyNDArray} {c : a.dtype.type → dt.type} (hc : DType.cast? a.dtype dt = some c)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.arr.ndim axis = some m)
    (keepdims : Bool) :
    a.reduceCast? dt op init axis keepdims =
      .ok ⟨dt, (a.arr.map c).reduceAxes (·.foldl op init) axis keepdims⟩ := by
  unfold reduceCast?
  rw [hc]
  simp only [NDArray.reduceAxesFoldMap?_eq op init c a.arr h, okOr]

/-- `reduceCast?` succeeds exactly when the cast is allowed and the axes are valid. -/
theorem reduceCast?_isOk_iff {dt : DType} (op : dt.type → dt.type → dt.type) (init : dt.type)
    (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool) :
    (a.reduceCast? dt op init axis keepdims).isOk ↔
      DType.castable a.dtype dt ∧ (axisMask a.arr.ndim axis).isSome := by
  rw [← DType.isSome_cast?]
  unfold reduceCast?
  split
  · rename_i hc
    simp [hc, Except.isOk, Except.toBool]
  · rename_i c hc
    have := NDArray.isSome_reduceAxesFoldMap? op init c a.arr axis keepdims
    unfold okOr
    split
    · rename_i r hr
      simp only [hr, Option.isSome_some] at this
      simp [hc, Except.isOk, Except.toBool, ← this]
    · rename_i hr
      simp only [hr, Option.isSome_none] at this
      simp [hc, Except.isOk, Except.toBool, ← this]

/-- When the cast is allowed, `reduceCast?` succeeds with the cumulative fold of the array of the
cast entries, when it exists. -/
theorem cumulativeCast?_eq_ok {dt : DType} (op : dt.type → dt.type → dt.type) (init : dt.type)
    {a : AnyNDArray} {c : a.dtype.type → dt.type} (hc : DType.cast? a.dtype dt = some c)
    {axis : Option Int} {includeInitial : Bool} {r : NDArray dt.type}
    (h : (a.arr.map c).cumulative? op init axis includeInitial = some r) :
    a.cumulativeCast? dt op init axis includeInitial = .ok ⟨dt, r⟩ := by
  unfold cumulativeCast?
  rw [hc]
  simp only [h, okOr]

/-- `cumulativeCast?` succeeds exactly when the cast is allowed and the axis is valid for the array,
counted as a 1-dimensional array if it is 0-dimensional. -/
theorem cumulativeCast?_isOk_iff {dt : DType} (op : dt.type → dt.type → dt.type) (init : dt.type)
    (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool) :
    (a.cumulativeCast? dt op init axis includeInitial).isOk ↔
      DType.castable a.dtype dt ∧ (NDArray.cumulativeAxis? (Nat.max a.arr.ndim 1) axis).isSome := by
  rw [← DType.isSome_cast?]
  unfold cumulativeCast?
  split
  · rename_i hc
    simp [hc, Except.isOk, Except.toBool]
  · rename_i c hc
    have := NDArray.isSome_cumulative? op init (a.arr.map c) axis includeInitial
    have e : (a.arr.map c).ndim = a.arr.ndim := rfl
    rw [e] at this
    unfold okOr
    split
    · rename_i r hr
      simp only [hr, Option.isSome_some] at this
      simp [hc, Except.isOk, Except.toBool, ← this]
    · rename_i hr
      simp only [hr, Option.isSome_none] at this
      simp [hc, Except.isOk, Except.toBool, ← this]

/-- `sumIn?` succeeds when the cast is allowed and the axes are valid: without a cast (`dt` the
data type of `a`), with `NDArray.sum`; with a cast `c`, with `NDArray.sumMap c`. -/
theorem sumIn?_eq_ok {dt : DType} {a : AnyNDArray} {c : a.dtype.type → dt.type}
    (hc : DType.cast? a.dtype dt = some c) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.arr.ndim axis = some m) (keepdims : Bool) :
    a.sumIn? dt axis keepdims =
      letI : Add dt.type := ⟨dt.add⟩
      letI : Zero dt.type := ⟨dt.zero⟩
      letI : PairwiseSumOps dt.type := dt.pairwiseSumOps
      .ok ⟨dt, if he : a.dtype = dt then (he ▸ a.arr : NDArray dt.type).sum axis keepdims
        else a.arr.sumMap c axis keepdims⟩ := by
  unfold sumIn?
  split
  · rename_i he
    obtain ⟨dt', x⟩ := a
    dsimp only at he
    subst he
    rw [@NDArray.sum?_eq dt'.type _ ⟨dt'.add⟩ ⟨dt'.zero⟩ dt'.pairwiseSumOps x axis m h keepdims]
    rfl
  · rename_i he
    rw [hc]
    simp only
    rw [@NDArray.sumMap?_eq _ _ _ _ ⟨dt.add⟩ ⟨dt.zero⟩ dt.pairwiseSumOps c a.arr axis m h keepdims]
    simp only [okOr]

/-- `sumIn?` succeeds exactly when the cast is allowed and the axes are valid. -/
theorem sumIn?_isOk_iff (dt : DType) (a : AnyNDArray) (axis : Option (List Int))
    (keepdims : Bool) :
    (a.sumIn? dt axis keepdims).isOk ↔
      DType.castable a.dtype dt ∧ (axisMask a.arr.ndim axis).isSome := by
  rw [← DType.isSome_cast?]
  unfold sumIn?
  split
  · rename_i he
    obtain ⟨dt', x⟩ := a
    dsimp only at he
    subst he
    have hs : (DType.cast? dt' dt').isSome = true := by
      rw [DType.isSome_cast?]; cases dt' <;> rfl
    have := @NDArray.isSome_sum? _ _ ⟨dt'.add⟩ ⟨dt'.zero⟩ dt'.pairwiseSumOps x axis keepdims
    unfold okOr
    split
    · rename_i r hr
      simp only [hr, Option.isSome_some] at this
      simp [hs, Except.isOk, Except.toBool, ← this]
    · rename_i hr
      simp only [hr, Option.isSome_none] at this
      simp [hs, Except.isOk, Except.toBool, ← this]
  · split
    · rename_i hc
      simp [hc, Except.isOk, Except.toBool]
    · rename_i c hc
      have := @NDArray.isSome_sumMap? _ _ _ _ ⟨dt.add⟩ ⟨dt.zero⟩ dt.pairwiseSumOps c a.arr axis
        keepdims
      unfold okOr
      split
      · rename_i r hr
        simp only [hr, Option.isSome_some] at this
        simp [hc, Except.isOk, Except.toBool, ← this]
      · rename_i hr
        simp only [hr, Option.isSome_none] at this
        simp [hc, Except.isOk, Except.toBool, ← this]

theorem sumDefault?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool) :
    a.sumDefault? axis keepdims = a.sumIn? a.dtype.sumType axis keepdims := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> rfl

theorem prodDefault?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool) :
    a.prodDefault? axis keepdims =
      a.reduceCast? a.dtype.sumType (DType.mul _) (DType.one _) axis keepdims := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> rfl

theorem cumulativeSumDefault?_eq (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool) :
    a.cumulativeSumDefault? axis includeInitial =
      a.cumulativeCast? a.dtype.sumType (DType.add _) (DType.zero _) axis includeInitial := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> rfl

theorem cumulativeProdDefault?_eq (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool) :
    a.cumulativeProdDefault? axis includeInitial =
      a.cumulativeCast? a.dtype.sumType (DType.mul _) (DType.one _) axis includeInitial := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> rfl

/-- `sum?` sums the entries in the data type `dtype`, by default `a.dtype.sumType`, in NumPy's
order (`sumIn?_eq_ok`). -/
theorem sum?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) :
    a.sum? axis keepdims dtype = a.sumIn? (dtype.getD a.dtype.sumType) axis keepdims := by
  unfold sum?
  dsimp only
  split
  · rename_i h
    rw [h, sumDefault?_eq]
  · rfl

/-- `prodIn?` is `reduceCast?` with the multiplication and the one of the data type. -/
theorem prodIn?_eq (dt : DType) (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool) :
    a.prodIn? dt axis keepdims = a.reduceCast? dt (DType.mul _) (DType.one _) axis keepdims := by
  rfl

/-- `cumulativeSumIn?` is `cumulativeCast?` with the addition and the zero of the data type. -/
theorem cumulativeSumIn?_eq (dt : DType) (a : AnyNDArray) (axis : Option Int)
    (includeInitial : Bool) :
    a.cumulativeSumIn? dt axis includeInitial =
      a.cumulativeCast? dt (DType.add _) (DType.zero _) axis includeInitial := by
  rfl

/-- `cumulativeProdIn?` is `cumulativeCast?` with the multiplication and the one of the data
type. -/
theorem cumulativeProdIn?_eq (dt : DType) (a : AnyNDArray) (axis : Option Int)
    (includeInitial : Bool) :
    a.cumulativeProdIn? dt axis includeInitial =
      a.cumulativeCast? dt (DType.mul _) (DType.one _) axis includeInitial := by
  rfl

/-- `prod?` casts the entries to `dtype`, by default `a.dtype.sumType`, and multiplies them in this
data type (`reduceCast?_eq_ok`). -/
theorem prod?_eq (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) :
    a.prod? axis keepdims dtype =
      a.reduceCast? (dtype.getD a.dtype.sumType) (DType.mul _) (DType.one _) axis keepdims := by
  unfold prod?
  dsimp only
  split
  · rename_i h
    rw [h, prodDefault?_eq]
  · rfl

/-- `cumulativeSum?` casts the entries to `dtype`, by default `a.dtype.sumType`, and sums them
cumulatively in this data type (`cumulativeCast?_eq_ok`). -/
theorem cumulativeSum?_eq (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool)
    (dtype : Option DType) :
    a.cumulativeSum? axis includeInitial dtype =
      a.cumulativeCast? (dtype.getD a.dtype.sumType) (DType.add _) (DType.zero _) axis
        includeInitial := by
  unfold cumulativeSum?
  dsimp only
  split
  · rename_i h
    rw [h, cumulativeSumDefault?_eq]
  · rfl

/-- `cumulativeProd?` casts the entries to `dtype`, by default `a.dtype.sumType`, and multiplies
them cumulatively in this data type (`cumulativeCast?_eq_ok`). -/
theorem cumulativeProd?_eq (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool)
    (dtype : Option DType) :
    a.cumulativeProd? axis includeInitial dtype =
      a.cumulativeCast? (dtype.getD a.dtype.sumType) (DType.mul _) (DType.one _) axis
        includeInitial := by
  unfold cumulativeProd?
  dsimp only
  split
  · rename_i h
    rw [h, cumulativeProdDefault?_eq]
  · rfl

/-- `sum?` succeeds exactly when the cast to `dtype` is allowed and the axes are valid; without
`dtype`, exactly when the axes are valid. -/
theorem sum?_isOk_iff (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) :
    (a.sum? axis keepdims dtype).isOk ↔
      DType.castable a.dtype (dtype.getD a.dtype.sumType) ∧ (axisMask a.arr.ndim axis).isSome := by
  rw [sum?_eq, sumIn?_isOk_iff]

/-- `prod?` succeeds exactly when the cast to `dtype` is allowed and the axes are valid. -/
theorem prod?_isOk_iff (a : AnyNDArray) (axis : Option (List Int)) (keepdims : Bool)
    (dtype : Option DType) :
    (a.prod? axis keepdims dtype).isOk ↔
      DType.castable a.dtype (dtype.getD a.dtype.sumType) ∧ (axisMask a.arr.ndim axis).isSome := by
  rw [prod?_eq, reduceCast?_isOk_iff]

/-- `cumulativeSum?` succeeds exactly when the cast to `dtype` is allowed and the axis is valid. -/
theorem cumulativeSum?_isOk_iff (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool)
    (dtype : Option DType) :
    (a.cumulativeSum? axis includeInitial dtype).isOk ↔
      DType.castable a.dtype (dtype.getD a.dtype.sumType) ∧
        (NDArray.cumulativeAxis? (Nat.max a.arr.ndim 1) axis).isSome := by
  rw [cumulativeSum?_eq, cumulativeCast?_isOk_iff]

/-- `cumulativeProd?` succeeds exactly when the cast to `dtype` is allowed and the axis is valid. -/
theorem cumulativeProd?_isOk_iff (a : AnyNDArray) (axis : Option Int) (includeInitial : Bool)
    (dtype : Option DType) :
    (a.cumulativeProd? axis includeInitial dtype).isOk ↔
      DType.castable a.dtype (dtype.getD a.dtype.sumType) ∧
        (NDArray.cumulativeAxis? (Nat.max a.arr.ndim 1) axis).isSome := by
  rw [cumulativeProd?_eq, cumulativeCast?_isOk_iff]

/-! ### The panicking versions -/

/-- `sum!` is the result of `sum?` when it succeeds. -/
theorem sum!_eq {a r : AnyNDArray} {axis : Option (List Int)} {keepdims : Bool}
    {dtype : Option DType} (h : a.sum? axis keepdims dtype = .ok r) :
    a.sum! axis keepdims dtype = r := by
  simp [sum!, h]

/-- `prod!` is the result of `prod?` when it succeeds. -/
theorem prod!_eq {a r : AnyNDArray} {axis : Option (List Int)} {keepdims : Bool}
    {dtype : Option DType} (h : a.prod? axis keepdims dtype = .ok r) :
    a.prod! axis keepdims dtype = r := by
  simp [prod!, h]

/-- `cumulativeSum!` is the result of `cumulativeSum?` when it succeeds. -/
theorem cumulativeSum!_eq {a r : AnyNDArray} {axis : Option Int} {includeInitial : Bool}
    {dtype : Option DType} (h : a.cumulativeSum? axis includeInitial dtype = .ok r) :
    a.cumulativeSum! axis includeInitial dtype = r := by
  simp [cumulativeSum!, h]

/-- `cumulativeProd!` is the result of `cumulativeProd?` when it succeeds. -/
theorem cumulativeProd!_eq {a r : AnyNDArray} {axis : Option Int} {includeInitial : Bool}
    {dtype : Option DType} (h : a.cumulativeProd? axis includeInitial dtype = .ok r) :
    a.cumulativeProd! axis includeInitial dtype = r := by
  simp [cumulativeProd!, h]

end AnyNDArray

end Numeric
