/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Compare.Defs
public import Numeric.NDArray.Compare.Impl
public import Numeric.Properties.NDArray.Compare.Impl
public import Numeric.NDArray.Broadcast
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Compare.Impl

/-!
# Comparisons of arrays: `isclose`, `allclose`, `array_equal`, `array_equiv`

* `isclose?` is NumPy's `isclose(a, b, rtol, atol, equal_nan)` for arrays of the same data type:
  entry by entry after broadcasting, `|x - y| ≤ atol + rtol * |y|` with `y` finite, or `x == y`, or
  (with `equal_nan`) both NaN (`closeEntry`). As in NumPy, integers and booleans are compared in
  `float64` (`IscloseType`), and on `float32` the tolerances are rounded to `float32`.
* `allclose?` is whether all the entries of `isclose?` are true.
* `arrayEqual` is NumPy's `array_equal(a, b, equal_nan)`: same shape and equal entries, NaNs equal to
  each other with `equal_nan` (`HasNaN`).
* `arrayEquiv` is NumPy's `array_equiv(a, b)`: the shapes broadcast together and the broadcast
  entries are equal.

`isclose?` is a composition of `zipWith?`, exposed so that the kernel evaluates it. `allclose?`,
`arrayEqual` and `arrayEquiv` are specifications written with lists, also exposed; their code is in
`@[csimp]` twins (`Numeric.NDArray.Compare.Impl`), which read the buffers in place and stop at the
first entry that fails. The comparisons of entries (`closeEntry`, `equalEntry`) are in
`Numeric.NDArray.Compare.Defs`.
-/

public section

universe u

namespace Numeric

namespace NDArray

variable {α β : Type} [Storage α]

/-- NumPy's `isclose(a, b, rtol, atol, equal_nan)`, for arrays of the same data type. `none` if the
shapes do not broadcast together. -/
@[expose] def isclose? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β] [LE β]
    [DecidableLE β] [BEq β] (a b : NDArray α) (rtol : Float := 1e-5) (atol : Float := 1e-8)
    (equalNan : Bool := false) : Option (NDArray Bool) :=
  zipWith? (fun x y => closeEntry rtol atol equalNan (IscloseType.toClose x : β)
    (IscloseType.toClose y)) a b

/-- NumPy's `allclose`: whether all the entries of `isclose?` are true. This is the specification;
the code is `allcloseImpl?` (`allclose?_eq_allcloseImpl?`). -/
@[expose] noncomputable def allclose? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β] [LE β]
    [DecidableLE β] [BEq β] (a b : NDArray α) (rtol : Float := 1e-5) (atol : Float := 1e-8)
    (equalNan : Bool := false) : Option Bool :=
  (isclose? a b rtol atol equalNan).map fun r => r.toList.all id

/-- NumPy's `array_equal(a, b, equal_nan)`: the same shape and equal entries (`arrayEqual_iff`).
This is the specification; the code is `arrayEqualImpl` (`arrayEqual_eq_arrayEqualImpl`). -/
@[expose] noncomputable def arrayEqual [BEq α] [HasNaN α] (a b : NDArray α) (equalNan : Bool := false) : Bool :=
  a.shape == b.shape && (a.toList.zip b.toList).all fun p => equalEntry equalNan p.1 p.2

/-- NumPy's `array_equiv(a, b)`: the shapes broadcast together and the broadcast entries are equal.
This is the specification; the code is `arrayEquivImpl` (`arrayEquiv_eq_arrayEquivImpl`). -/
@[expose] noncomputable def arrayEquiv [BEq α] (a b : NDArray α) : Bool :=
  match zipWith? (fun x y => x == y) a b with
  | some r => r.toList.all id
  | none => false

/-- The pairs of entries of two lists of the same length all satisfy `g` when `g` holds at every
position. -/
theorem all_zip_eq_true_iff {δ ε : Type} (l : List δ) (l' : List ε) (h : l.length = l'.length)
    (g : δ × ε → Bool) :
    (l.zip l').all g = true ↔ ∀ k (hk : k < l.length), g (l[k], l'[k]'(h ▸ hk)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro H k hk
    exact H _ (List.mem_iff_getElem.2 ⟨k, by simp [h] at hk ⊢; lia, List.getElem_zip ..⟩)
  · intro H p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip] at hk
    rw [List.getElem_zip]
    exact H k (by lia)

/-- The code of `arrayEqual` computes `arrayEqual`. -/
@[csimp] theorem arrayEqual_eq_arrayEqualImpl : @arrayEqual = @arrayEqualImpl := by
  funext α _ _ _ a b equalNan
  unfold arrayEqual arrayEqualImpl
  by_cases h : a.shape = b.shape
  · simp only [h, beq_self_eq_true, Bool.true_and, ↓reduceDIte]
    apply Bool.eq_iff_iff.2
    rw [all_zip_eq_true_iff _ _ (by simp [toList, h]), allEntries2_eq_true_iff_toArray]
    simp [toList]
  · simp [h]

/-- On arrays of the same shape, the specification of `allclose?` and `arrayEquiv` is
`allEntries2`. -/
theorem toList_all_zipWith_of_shape_eq {β : Type} [Storage β] (f : α → β → Bool) (a : NDArray α)
    (b : NDArray β) (hs : a.shape = b.shape) :
    (zipWith? f a b).map (fun r => r.toList.all id) = some (allEntries2 f a b hs) := by
  have hr : broadcastShapes a.shape b.shape = some a.shape := by rw [← hs, broadcastShapes_self]
  unfold zipWith?
  split
  · rename_i r h
    rw [Option.map_some, ← allTrue_eq, allTrue_zipWith_of_shape_eq f a b hs]
  · rename_i h
    rw [hr] at h
    cases h

/-- The code of `arrayEquiv` computes `arrayEquiv`. -/
@[csimp] theorem arrayEquiv_eq_arrayEquivImpl : @arrayEquiv = @arrayEquivImpl := by
  funext α _ _ a b
  unfold arrayEquiv arrayEquivImpl
  by_cases h : a.shape = b.shape
  · have := toList_all_zipWith_of_shape_eq (fun x y => x == y) a b h
    simp only [h, ↓reduceDIte]
    revert this
    cases zipWith? (fun x y => x == y) a b <;> simp
  · simp only [h, ↓reduceDIte, allEntriesBroadcast?_eq]
    cases zipWith? (fun x y => x == y) a b with
    | none => rfl
    | some r => simp only [Option.map_some, Option.getD_some, allTrue_eq]

/-- The code of `allclose?` computes `allclose?`. -/
@[csimp] theorem allclose?_eq_allcloseImpl? : @allclose? = @allcloseImpl? := by
  funext α β _ _ _ _ _ _ _ _ _ _ a b rtol atol equalNan
  unfold allclose? allcloseImpl? isclose?
  by_cases h : a.shape = b.shape
  · simp only [h, ↓reduceDIte]
    exact toList_all_zipWith_of_shape_eq _ a b h
  · simp only [h, ↓reduceDIte, allEntriesBroadcast?_eq]
    congr 1
    funext r
    exact (allTrue_eq r).symm

end NDArray

end Numeric
