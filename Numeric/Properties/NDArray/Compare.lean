/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Compare
public import Numeric.Properties.NDArray.Broadcast
import all Numeric.NDArray.Compare
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Compare`

* `isclose?`: `isSome_isclose?_iff` (the shapes broadcast together), `shape_isclose?`,
  `getElem_isclose?` (the entries are `closeEntry` of the broadcast entries), `isclose?_eq`.
* `allclose?`: `isSome_allclose?_iff`, `allclose?_eq_some_true_iff` (true exactly when the broadcast
  entries are close at every multi-index), `allclose?_eq`.
* `arrayEquiv_eq`: whether all the broadcast entries are equal, which `toList_all_iff` turns into a
  statement on every multi-index.
* `arrayEqual_iff`: `arrayEqual` is the equality of the shapes and of the entries (NaNs equal to each
  other with `equal_nan`).
-/

public section

namespace Numeric

open Shape

namespace NDArray

variable {α β : Type} [Storage α]

/-- All the entries of a Boolean array are true iff its list of entries has only `true`. -/
theorem toList_all_iff (r : NDArray Bool) :
    r.toList.all id = true ↔ ∀ (j : List Nat) (hj : InBounds j r.shape), r[j] = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    rw [getElem_eq_toArray]
    exact h _ (by simp [toList])
  · intro h x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    have hk' : k < r.toArray.size := by simpa [toList] using hk
    simp only [toList, Array.getElem_toList, id]
    rw [getElem_toArray r k hk']
    exact h _ _

/-- `isclose?` of arrays whose shapes broadcast together is `closeEntry` of the broadcast entries. -/
theorem isclose?_eq [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol atol : Float) (equalNan : Bool)
    {r : Shape} (h : broadcastShapes a.shape b.shape = some r) :
    a.isclose? b rtol atol equalNan = some (zipWith (fun x y => closeEntry rtol atol equalNan
      (IscloseType.toClose x : β) (IscloseType.toClose y)) a b r h) :=
  zipWith?_eq _ a b h

/-- `isclose?` fails when the shapes do not broadcast together. -/
theorem isclose?_eq_none [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol atol : Float) (equalNan : Bool)
    (h : broadcastShapes a.shape b.shape = none) :
    (a.isclose? b rtol atol equalNan (β := β)) = none :=
  zipWith?_eq_none _ a b h

/-- `isclose?` succeeds exactly when the shapes broadcast together. -/
theorem isSome_isclose?_iff [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol atol : Float) (equalNan : Bool) :
    (a.isclose? b rtol atol equalNan (β := β)).isSome ↔
      (broadcastShapes a.shape b.shape).isSome := by
  cases h : broadcastShapes a.shape b.shape with
  | none => simp [isclose?_eq_none (β := β) a b rtol atol equalNan h]
  | some r => simp [isclose?_eq (β := β) a b rtol atol equalNan h]

/-- `isclose?` has the broadcast shape. -/
theorem shape_isclose? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] {a b : NDArray α} {rtol atol : Float} {equalNan : Bool}
    {r : Shape} (h : broadcastShapes a.shape b.shape = some r) {c : NDArray Bool}
    (hc : a.isclose? b rtol atol equalNan (β := β) = some c) : c.shape = r := by
  rw [isclose?_eq a b rtol atol equalNan h] at hc
  cases hc
  exact shape_zipWith ..

/-- The entry of `isclose?` at `j` is `closeEntry` (NumPy's `|x - y| ≤ atol + rtol * |y|`, with its
treatment of infinities and NaNs) of the entries of `a` and `b` broadcast to `j`. -/
theorem getElem_isclose? [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] {a b : NDArray α} {rtol atol : Float} {equalNan : Bool}
    {r : Shape} (h : broadcastShapes a.shape b.shape = some r) {c : NDArray Bool}
    (hc : a.isclose? b rtol atol equalNan (β := β) = some c) (j : List Nat)
    (hj : InBounds j c.shape) :
    c[j] = closeEntry rtol atol equalNan
      (IscloseType.toClose (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes h).1 (shape_isclose? h hc ▸ hj))) : β)
      (IscloseType.toClose (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
        (broadcastsTo_of_broadcastShapes h).2 (shape_isclose? h hc ▸ hj)))) := by
  have e := hc
  rw [isclose?_eq a b rtol atol equalNan h] at e
  cases e
  rw [getElem_zipWith]

/-- `allclose?` is whether every entry of `isclose?` is true. -/
theorem allclose?_eq [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol atol : Float) (equalNan : Bool) :
    a.allclose? b rtol atol equalNan (β := β) =
      (a.isclose? b rtol atol equalNan (β := β)).map fun r => r.toList.all id := by
  rfl

/-- `allclose?` succeeds exactly when the shapes broadcast together. -/
theorem isSome_allclose?_iff [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β] [Mul β]
    [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol atol : Float) (equalNan : Bool) :
    (a.allclose? b rtol atol equalNan (β := β)).isSome ↔
      (broadcastShapes a.shape b.shape).isSome := by
  rw [allclose?_eq, Option.isSome_map, isSome_isclose?_iff]

/-- `allclose?` of arrays whose shapes broadcast together is true exactly when the broadcast entries
are close (`closeEntry`) at every multi-index of the broadcast shape. -/
theorem allclose?_eq_some_true_iff [IscloseType α β] [NumOps β] [CloseFloat β] [Sub β] [Add β]
    [Mul β] [LE β] [DecidableLE β] [BEq β] (a b : NDArray α) (rtol atol : Float) (equalNan : Bool)
    {r : Shape} (h : broadcastShapes a.shape b.shape = some r) :
    a.allclose? b rtol atol equalNan (β := β) = some true ↔
      ∀ (j : List Nat) (hj : InBounds j r), closeEntry rtol atol equalNan
        (IscloseType.toClose (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes h).1 hj)) : β)
        (IscloseType.toClose (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex
          (broadcastsTo_of_broadcastShapes h).2 hj))) = true := by
  rw [allclose?_eq, isclose?_eq a b rtol atol equalNan h, Option.map_some, Option.some.injEq,
    toList_all_iff]
  have hs := shape_zipWith (fun x y => closeEntry rtol atol equalNan
    (IscloseType.toClose x : β) (IscloseType.toClose y)) a b r h
  constructor
  · intro H j hj
    have := H j (by rw [hs]; exact hj)
    rwa [getElem_zipWith] at this
  · intro H j hj
    rw [getElem_zipWith]
    exact H j (by rw [hs] at hj; exact hj)

/-- `array_equal`: the same shape, and entries equal at every multi-index. -/
theorem arrayEqual_iff [BEq α] [HasNaN α] (a b : NDArray α) (equalNan : Bool) :
    a.arrayEqual b equalNan = true ↔
      ∃ h : a.shape = b.shape, ∀ (j : List Nat) (hj : InBounds j a.shape),
        equalEntry equalNan a[j] (b[j]'(h ▸ hj)) = true := by
  unfold arrayEqual
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hs, hall⟩
    refine ⟨hs, fun j hj => ?_⟩
    have hk : flatIndex a.shape j < a.toList.length := by
      simpa [toList] using flatIndex_lt hj
    have hk' : flatIndex a.shape j < b.toList.length := by
      simpa [toList, hs] using flatIndex_lt (hs ▸ hj)
    have hlen : flatIndex a.shape j < (a.toList.zip b.toList).length := by
      rw [List.length_zip]; exact Nat.lt_min.2 ⟨hk, hk'⟩
    have hmem := List.getElem_mem hlen
    have := hall _ hmem
    simp only [List.getElem_zip] at this
    rw [getElem_eq_toArray, getElem_eq_toArray]
    simpa [toList, hs] using this
  · rintro ⟨hs, hall⟩
    refine ⟨hs, fun p hp => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [List.length_zip] at hk
    have hk2 := Nat.lt_min.1 hk
    have hka : k < a.toArray.size := by simpa [toList] using hk2.1
    have hkb : k < b.toArray.size := by simpa [toList] using hk2.2
    simp only [List.getElem_zip, toList, Array.getElem_toList]
    rw [getElem_toArray a k hka, getElem_toArray b k hkb]
    have hu := hall (unflattenIndex a.shape k) (inBounds_unflattenIndex (by simpa using hka))
    simpa [hs] using hu

/-- `array_equiv` of arrays whose shapes broadcast together: whether all the broadcast entries
are equal (see `toList_all_iff`). -/
theorem arrayEquiv_eq [BEq α] (a b : NDArray α) {r : Shape}
    (h : broadcastShapes a.shape b.shape = some r) :
    a.arrayEquiv b = (zipWith (fun x y => x == y) a b r h).toList.all id := by
  unfold arrayEquiv
  rw [zipWith?_eq _ a b h]

/-- `array_equiv` is false when the shapes do not broadcast together. -/
theorem arrayEquiv_eq_false [BEq α] (a b : NDArray α)
    (h : broadcastShapes a.shape b.shape = none) : a.arrayEquiv b = false := by
  unfold arrayEquiv
  rw [zipWith?_eq_none _ a b h]

end NDArray

end Numeric
