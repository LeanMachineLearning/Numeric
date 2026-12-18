/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Join
public import Numeric.Storage.Sort
public import Numeric.Properties.FloatOrder

/-!
# Sort orders and lanes

`SortOrder α` gives NumPy's orders on `α`, ascending and descending, total preorders; the code of
`sort` and `argsort` (`Numeric.NDArray.Sort.Impl`) uses their laws.

A *lane* of an array along `axis` is the list of its entries whose coordinates outside `axis` are
fixed (`NDArray.lane`). The specifications of `Numeric.NDArray.Sort` read their entries from the
lanes, and so does `mapLanesImpl`, the code of `mapLanes` (`Numeric.NDArray.Sort.Impl`).
-/

public section

universe u

namespace Numeric

open Shape

/-! ### Sort orders -/

/-- NumPy's sort orders on `α`, as Boolean comparisons: `le` for ascending sorts, `ge` for descending
sorts. Elements that compare both ways keep their order in a stable sort. Both are total preorders
(transitive and total), which lets the code of the sorts skip the merges of runs already in order. -/
class SortOrder (α : Type u) where
  /-- The comparison of ascending sorts. -/
  le : α → α → Bool
  /-- The comparison of descending sorts. -/
  ge : α → α → Bool
  /-- `le` is a total preorder. -/
  isTotalPreorder_le : Storage.IsTotalPreorder le
  /-- `ge` is a total preorder. -/
  isTotalPreorder_ge : Storage.IsTotalPreorder ge

namespace SortOrder

variable {α : Type u}

/-- The comparison of an ascending or a descending sort. -/
@[expose] def cmp [SortOrder α] (descending : Bool) : α → α → Bool := if descending then ge else le

/-- The comparisons of an ascending or a descending sort are total preorders. -/
theorem isTotalPreorder_cmp [SortOrder α] (descending : Bool) :
    Storage.IsTotalPreorder (cmp (α := α) descending) := by
  cases descending
  · exact isTotalPreorder_le
  · exact isTotalPreorder_ge

/-- The sort orders of a type with a decidable linear preorder `≤`. -/
@[expose, reducible] def ofLE (α : Type u) [LE α] [DecidableLE α] [Std.IsLinearPreorder α] :
    SortOrder α where
  le x y := decide (x ≤ y)
  ge x y := decide (y ≤ x)
  isTotalPreorder_le := by
    refine ⟨fun a b c hab hbc => ?_, fun a b => ?_⟩
    · simp only [decide_eq_true_eq] at hab hbc ⊢
      exact Std.le_trans hab hbc
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Std.le_total
  isTotalPreorder_ge := by
    refine ⟨fun a b c hab hbc => ?_, fun a b => ?_⟩
    · simp only [decide_eq_true_eq] at hab hbc ⊢
      exact Std.le_trans hbc hab
    · simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact Std.le_total

/-- NumPy's sort orders on floats: NaNs come last, in both orders. They are total preorders when `≤`
is transitive, and total on the numbers that are not NaN. -/
@[expose, reducible] def ofFloat (α : Type u) [LE α] [DecidableLE α] (isNaN : α → Bool)
    (le_trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (le_total : ∀ {x y : α}, isNaN x = false → isNaN y = false → x ≤ y ∨ y ≤ x) : SortOrder α where
  le x y := if isNaN x then isNaN y else isNaN y || decide (x ≤ y)
  ge x y := if isNaN x then isNaN y else isNaN y || decide (y ≤ x)
  isTotalPreorder_le := by
    refine ⟨fun a b c hab hbc => ?_, fun a b => ?_⟩
    · cases ha : isNaN a <;> cases hb : isNaN b <;> cases hc : isNaN c <;>
        simp_all only [↓reduceIte, Bool.false_or, decide_eq_true_eq, Bool.true_or, Bool.false_eq_true]
      exact le_trans hab hbc
    · show ((if isNaN a then isNaN b else isNaN b || decide (a ≤ b)) ||
        (if isNaN b then isNaN a else isNaN a || decide (b ≤ a))) = true
      cases ha : isNaN a <;> cases hb : isNaN b <;> simp
      exact le_total ha hb
  isTotalPreorder_ge := by
    refine ⟨fun a b c hab hbc => ?_, fun a b => ?_⟩
    · cases ha : isNaN a <;> cases hb : isNaN b <;> cases hc : isNaN c <;>
        simp_all only [↓reduceIte, Bool.false_or, decide_eq_true_eq, Bool.true_or, Bool.false_eq_true]
      exact le_trans hbc hab
    · show ((if isNaN a then isNaN b else isNaN b || decide (b ≤ a)) ||
        (if isNaN b then isNaN a else isNaN a || decide (a ≤ b))) = true
      cases ha : isNaN a <;> cases hb : isNaN b <;> simp
      exact (le_total ha hb).symm

end SortOrder

/-- The comparisons of `Float` are transitive, and total on the numbers that are not NaN
(`Float.le_trans`, `Float.le_total`), so NumPy's sort orders, NaNs last, are total preorders. -/
instance : SortOrder Float := .ofFloat Float Float.isNaN Float.le_trans Float.le_total
/-- The comparisons of `Float32` are transitive, and total on the numbers that are not NaN, so
NumPy's sort orders, NaNs last, are total preorders. -/
instance : SortOrder Float32 := .ofFloat Float32 Float32.isNaN Float32.le_trans Float32.le_total
instance : SortOrder Nat := .ofLE Nat
instance : SortOrder Int := .ofLE Int
instance : SortOrder Int8 := .ofLE Int8
instance : SortOrder Int16 := .ofLE Int16
instance : SortOrder Int32 := .ofLE Int32
instance : SortOrder Int64 := .ofLE Int64
instance : SortOrder UInt8 := .ofLE UInt8
instance : SortOrder UInt16 := .ofLE UInt16
instance : SortOrder UInt32 := .ofLE UInt32
instance : SortOrder UInt64 := .ofLE UInt64

/-- `false` before `true`, as in NumPy. -/
instance : SortOrder Bool where
  le x y := !x || y
  ge x y := x || !y
  isTotalPreorder_le := ⟨by decide, by decide⟩
  isTotalPreorder_ge := ⟨by decide, by decide⟩

/-- The sort orders of `α` are total preorders: the hypotheses of the theorems on the order of sorted
arrays. Every `SortOrder` is lawful (its laws are fields of `SortOrder`); the class names the
hypotheses of these theorems. -/
class LawfulSortOrder (α : Type u) [SortOrder α] : Prop where
  le_trans : ∀ a b c : α, SortOrder.le a b → SortOrder.le b c → SortOrder.le a c
  le_total : ∀ a b : α, SortOrder.le a b || SortOrder.le b a
  ge_trans : ∀ a b c : α, SortOrder.ge a b → SortOrder.ge b c → SortOrder.ge a c
  ge_total : ∀ a b : α, SortOrder.ge a b || SortOrder.ge b a

instance {α : Type u} [SortOrder α] : LawfulSortOrder α where
  le_trans := SortOrder.isTotalPreorder_le.1
  le_total := SortOrder.isTotalPreorder_le.2
  ge_trans := SortOrder.isTotalPreorder_ge.1
  ge_total := SortOrder.isTotalPreorder_ge.2

/-- `==` agrees with NumPy's ascending sort order: two entries are equal when each comes before the
other, unless the first one is not equal to itself (a NaN, equal to nothing). Then whether an entry
is `==` to one of the entries of an array is decided by a bisection of the sorted entries, as the
code of `NDArray.isin` does. -/
class LawfulSortBEq (α : Type u) [BEq α] [SortOrder α] : Prop where
  beq_eq : ∀ x y : α, (x == y) = (SortOrder.le x y && SortOrder.le y x && (x == x))

/-- The sort orders of a decidable linear order with a lawful `==` agree with it. -/
theorem LawfulSortBEq.ofLE (α : Type u) [LE α] [DecidableLE α] [Std.IsLinearOrder α] [BEq α]
    [LawfulBEq α] : @LawfulSortBEq α _ (SortOrder.ofLE α) := by
  letI := SortOrder.ofLE α
  refine ⟨fun x y => ?_⟩
  show (x == y) = (decide (x ≤ y) && decide (y ≤ x) && (x == x))
  rw [beq_self_eq_true, Bool.and_true, Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro rfl; exact ⟨Std.le_refl x, Std.le_refl x⟩
  · rintro ⟨h1, h2⟩; exact Std.le_antisymm h1 h2

instance : LawfulSortBEq Nat := .ofLE Nat
instance : LawfulSortBEq Int := .ofLE Int
instance : LawfulSortBEq Int8 := .ofLE Int8
instance : LawfulSortBEq Int16 := .ofLE Int16
instance : LawfulSortBEq Int32 := .ofLE Int32
instance : LawfulSortBEq Int64 := .ofLE Int64
instance : LawfulSortBEq UInt8 := .ofLE UInt8
instance : LawfulSortBEq UInt16 := .ofLE UInt16
instance : LawfulSortBEq UInt32 := .ofLE UInt32
instance : LawfulSortBEq UInt64 := .ofLE UInt64

instance : LawfulSortBEq Bool where
  beq_eq := by decide

/-- On floats, `==` holds between two numbers each `≤` the other (`0.0 == -0.0`), and never for a
NaN. -/
instance : LawfulSortBEq Float where
  beq_eq x y := by
    show (x == y) = ((if x.isNaN then y.isNaN else y.isNaN || decide (x ≤ y)) &&
      (if y.isNaN then x.isNaN else x.isNaN || decide (y ≤ x)) && (x == x))
    rw [Float.beq_self_eq_not_isNaN, Bool.eq_iff_iff, Float.beq_iff_le_and_le]
    cases hx : x.isNaN <;> cases hy : y.isNaN
    · simp
    · simp [Float.not_le_of_isNaN_right x hy]
    · simp [Float.not_le_of_isNaN_left y hx]
    · simp [Float.not_le_of_isNaN_left y hx]

/-- On floats, `==` holds between two numbers each `≤` the other, and never for a NaN. -/
instance : LawfulSortBEq Float32 where
  beq_eq x y := by
    show (x == y) = ((if x.isNaN then y.isNaN else y.isNaN || decide (x ≤ y)) &&
      (if y.isNaN then x.isNaN else x.isNaN || decide (y ≤ x)) && (x == x))
    rw [Float32.beq_self_eq_not_isNaN, Bool.eq_iff_iff, Float32.beq_iff_le_and_le]
    cases hx : x.isNaN <;> cases hy : y.isNaN
    · simp
    · simp [Float32.not_le_of_isNaN_right x hy]
    · simp [Float32.not_le_of_isNaN_left y hx]
    · simp [Float32.not_le_of_isNaN_left y hx]

theorem getD_lt_of_inBounds {s : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j s) : j.getD axis 0 < s.getD axis 0 := by
  have : s.getD axis 0 = s[axis] := by simp [List.getD_eq_getElem?_getD, hax]
  rw [this]
  exact hj.getD_lt hax

namespace NDArray

variable {α : Type u} [Storage α]

/-- The lane of `a` along `axis` through `i`, a multi-index of the other axes: the list of the
entries of `a` at `i` with `k` inserted at position `axis`, for `k` below the length of `axis`
(`lane_eq_ofFn`). -/
@[expose] def lane (a : NDArray α) (axis : Nat) (i : List Nat) : List α :=
  (List.range (a.shape.getD axis 0)).filterMap fun k => a[i.insertIdx axis k]?

theorem lane_eq_ofFn (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    a.lane axis i =
      List.ofFn fun k : Fin (a.shape.getD axis 0) => a[i.insertIdx axis k]'(select_inBounds k.2 hi) :=
  List.filterMap_range_eq_ofFn _ _ fun _ => getElem?_pos a _ _

theorem length_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) : (a.lane axis i).length = a.shape.getD axis 0 := by
  simp [lane_eq_ofFn a axis hi]

theorem getD_lt_length_lane (a : NDArray α) {axis : Nat} (hax : axis < a.ndim) {j : List Nat}
    (hj : InBounds j a.shape) : j.getD axis 0 < (a.lane axis (j.eraseIdx axis)).length := by
  rw [length_lane a axis (hj.eraseIdx axis)]
  exact getD_lt_of_inBounds hax hj

theorem getElem_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) (k : Nat) (hk : k < (a.lane axis i).length) :
    (a.lane axis i)[k] =
      a[i.insertIdx axis k]'(select_inBounds (by rwa [length_lane a axis hi] at hk) hi) := by
  simp [lane_eq_ofFn a axis hi]

end NDArray

end Numeric
