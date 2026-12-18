/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold

/-!
# The order of floats

The comparisons of `Float` and `Float32`, which core defines through a logical model
(`Float.Model`): `≤` is transitive, and total on the numbers that are not NaN; a NaN is comparable
with nothing.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core and the other files of `Numeric/ForLean`. They are named in
core's namespaces (`Float.Model.UnpackedFloat`, `Float`, `Float32`), as candidates for Lean core.
Four are copies of lemmas of Batteries (`Batteries.Data.Float.Lemmas.Order`), with the same name and
signature: `Float.Model.UnpackedFloat.compare_swap`, `Float.Model.UnpackedFloat.le_trans`,
`Float.le_trans` and `Float32.le_trans`. Lean accepts a theorem that two imported modules declare
with the same statement, so a project can import both Numeric and Batteries; the copies go once
these lemmas are in Lean core.
-/

@[expose] public section

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

namespace Float.Model.UnpackedFloat

/-- The comparison of signs: negative before positive. -/
@[simp] theorem Sign.compare_eq (s t : Sign) : compare s t = match s, t with
    | .negative, .negative => .eq
    | .negative, .positive => .lt
    | .positive, .negative => .gt
    | .positive, .positive => .eq := by
  cases s <;> cases t <;> rfl

-- Copied from Batteries (Batteries/Data/Float/Lemmas/Order.lean) with the same name and signature;
-- remove once it is in core.
/-- Comparing the other way swaps the result. -/
protected theorem compare_swap (a b : UnpackedFloat) :
    b.compare a = (a.compare b).map Ordering.swap := by
  rcases a with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₁, e₁, _⟩ <;>
    rcases b with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₂, e₂, _⟩ <;>
    simp [UnpackedFloat.compare, Ordering.swap_then, Int.compare_swap, Nat.compare_swap]

/-- Two unpacked floats are comparable exactly when neither is NaN. -/
theorem compare_eq_none_iff (a b : UnpackedFloat) :
    a.compare b = none ↔ a.isNaN = true ∨ b.isNaN = true := by
  rcases a with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₁, e₁, _⟩ <;>
    rcases b with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₂, e₂, _⟩ <;>
    simp [UnpackedFloat.compare, UnpackedFloat.isNaN]

/-- An unpacked float that is not NaN is equal to itself. -/
theorem compare_self (a : UnpackedFloat) (ha : a.isNaN = false) : a.compare a = some .eq := by
  rcases a with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₁, e₁, _⟩ <;>
    simp_all [UnpackedFloat.compare, UnpackedFloat.isNaN]

-- Copied from Batteries (Batteries/Data/Float/Lemmas/Order.lean) with the same name and signature;
-- remove once it is in core.
/-- `≤` of unpacked floats is transitive. -/
protected theorem le_trans {a b c : UnpackedFloat} : a.le b → b.le c → a.le c := by
  intro hab hbc
  rcases a with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₁, e₁, _⟩ <;>
    rcases b with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₂, e₂, _⟩ <;>
    rcases c with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₃, e₃, _⟩ <;>
    simp_all [UnpackedFloat.le, UnpackedFloat.compare, Ordering.swap_then, Int.compare_swap,
      Nat.compare_swap, Ordering.isLE_then_iff_or, Int.compare_eq_lt, Nat.isLE_compare] <;> lia

/-- `≤` of unpacked floats is total on the numbers that are not NaN. -/
theorem le_total {a b : UnpackedFloat} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    a.le b = true ∨ b.le a = true := by
  simp only [UnpackedFloat.le, UnpackedFloat.compare_swap a b]
  cases hc : a.compare b with
  | none => simp [compare_eq_none_iff, ha, hb] at hc
  | some o => cases o <;> simp

/-- On the numbers that are not NaN, `a < b` is `¬ b ≤ a`. -/
theorem lt_iff_not_le {a b : UnpackedFloat} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    a.lt b = true ↔ ¬ b.le a = true := by
  simp only [UnpackedFloat.lt, UnpackedFloat.le, UnpackedFloat.compare_swap a b]
  cases hc : a.compare b with
  | none => simp [compare_eq_none_iff, ha, hb] at hc
  | some o => cases o <;> simp

/-- A NaN is not `≤` anything. -/
theorem le_eq_false_of_isNaN_left {a : UnpackedFloat} (b : UnpackedFloat) (ha : a.isNaN = true) :
    a.le b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inl ha)
  simp [UnpackedFloat.le, this]

/-- Nothing is `≤` a NaN. -/
theorem le_eq_false_of_isNaN_right (a : UnpackedFloat) {b : UnpackedFloat} (hb : b.isNaN = true) :
    a.le b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inr hb)
  simp [UnpackedFloat.le, this]

/-- A NaN is not `<` anything. -/
theorem lt_eq_false_of_isNaN_left {a : UnpackedFloat} (b : UnpackedFloat) (ha : a.isNaN = true) :
    a.lt b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inl ha)
  simp [UnpackedFloat.lt, this]

/-- Nothing is `<` a NaN. -/
theorem lt_eq_false_of_isNaN_right (a : UnpackedFloat) {b : UnpackedFloat} (hb : b.isNaN = true) :
    a.lt b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inr hb)
  simp [UnpackedFloat.lt, this]

/-- An unpacked float is `==` to itself exactly when it is not NaN. -/
theorem beq_self_eq_not_isNaN (a : UnpackedFloat) : a.beq a = !a.isNaN := by
  cases h : a.isNaN
  · simp [UnpackedFloat.beq, compare_self a h]
  · have : a.compare a = none := (compare_eq_none_iff a a).2 (.inl h)
    simp [UnpackedFloat.beq, this]

/-- Two unpacked floats are `==` exactly when each is `≤` the other. -/
theorem beq_iff_le_and_le (a b : UnpackedFloat) :
    a.beq b = true ↔ a.le b = true ∧ b.le a = true := by
  simp only [UnpackedFloat.beq, UnpackedFloat.le, UnpackedFloat.compare_swap a b]
  cases a.compare b with
  | none => simp
  | some o => cases o <;> simp

end Float.Model.UnpackedFloat

namespace Float

/-- `x ≤ y` on floats is `≤` of their unpacked models. -/
theorem le_iff_unpack_le (x y : Float) : x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  show decide (x.toModel ≤ y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- `x < y` on floats is `<` of their unpacked models. -/
theorem lt_iff_unpack_lt (x y : Float) : x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true := by
  show decide (x.toModel < y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- A float is NaN when its unpacked model is. -/
theorem isNaN_eq_unpack_isNaN (x : Float) : x.isNaN = x.toModel.unpack.isNaN := by rfl

-- Copied from Batteries (Batteries/Data/Float/Lemmas/Order.lean) with the same name and signature;
-- remove once it is in core.
/-- `≤` of floats is transitive. -/
protected theorem le_trans {x y z : Float} : x ≤ y → y ≤ z → x ≤ z := by
  intro hxy hyz
  rw [le_iff_unpack_le] at *
  exact Model.UnpackedFloat.le_trans hxy hyz

/-- `≤` of floats is total on the numbers that are not NaN. -/
theorem le_total {x y : Float} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x ≤ y ∨ y ≤ x := by
  rw [le_iff_unpack_le, le_iff_unpack_le]
  exact Model.UnpackedFloat.le_total hx hy

/-- On the floats that are not NaN, `x < y` is `¬ y ≤ x`. -/
theorem lt_iff_not_le {x y : Float} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x < y ↔ ¬ y ≤ x := by
  rw [lt_iff_unpack_lt, le_iff_unpack_le]
  exact Model.UnpackedFloat.lt_iff_not_le hx hy

/-- A NaN is not `≤` any float. -/
theorem not_le_of_isNaN_left {x : Float} (y : Float) (hx : x.isNaN = true) : ¬ x ≤ y := by
  rw [le_iff_unpack_le, Model.UnpackedFloat.le_eq_false_of_isNaN_left _ hx]
  simp

/-- No float is `≤` a NaN. -/
theorem not_le_of_isNaN_right (x : Float) {y : Float} (hy : y.isNaN = true) : ¬ x ≤ y := by
  rw [le_iff_unpack_le, Model.UnpackedFloat.le_eq_false_of_isNaN_right _ hy]
  simp

/-- A NaN is not `<` any float. -/
theorem not_lt_of_isNaN_left {x : Float} (y : Float) (hx : x.isNaN = true) : ¬ x < y := by
  rw [lt_iff_unpack_lt, Model.UnpackedFloat.lt_eq_false_of_isNaN_left _ hx]
  simp

/-- No float is `<` a NaN. -/
theorem not_lt_of_isNaN_right (x : Float) {y : Float} (hy : y.isNaN = true) : ¬ x < y := by
  rw [lt_iff_unpack_lt, Model.UnpackedFloat.lt_eq_false_of_isNaN_right _ hy]
  simp

/-- Two floats are `==` exactly when each is `≤` the other. -/
theorem beq_iff_le_and_le (x y : Float) : (x == y) = true ↔ x ≤ y ∧ y ≤ x := by
  rw [le_iff_unpack_le, le_iff_unpack_le]
  exact Model.UnpackedFloat.beq_iff_le_and_le _ _

/-- A float is `==` to itself exactly when it is not NaN. -/
theorem beq_self_eq_not_isNaN (x : Float) : (x == x) = !x.isNaN := by
  show x.toModel.unpack.beq x.toModel.unpack = _
  rw [Model.UnpackedFloat.beq_self_eq_not_isNaN]
  rfl

/-- The unpacked model of `∞`. -/
theorem unpack_inf : Float.inf.toModel.unpack = .infinity .positive := by rfl

/-- The unpacked model of `-∞`. -/
theorem unpack_neg_inf : (-Float.inf).toModel.unpack = .infinity .negative := by rfl

end Float

namespace Float32

/-- `x ≤ y` on `Float32` is `≤` of their unpacked models. -/
theorem le_iff_unpack_le (x y : Float32) :
    x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  show decide (x.toModel ≤ y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- `x < y` on `Float32` is `<` of their unpacked models. -/
theorem lt_iff_unpack_lt (x y : Float32) :
    x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true := by
  show decide (x.toModel < y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- A `Float32` is NaN when its unpacked model is. -/
theorem isNaN_eq_unpack_isNaN (x : Float32) : x.isNaN = x.toModel.unpack.isNaN := by rfl

-- Copied from Batteries (Batteries/Data/Float/Lemmas/Order.lean) with the same name and signature;
-- remove once it is in core.
/-- `≤` of `Float32` is transitive. -/
protected theorem le_trans {x y z : Float32} : x ≤ y → y ≤ z → x ≤ z := by
  intro hxy hyz
  rw [le_iff_unpack_le] at *
  exact Float.Model.UnpackedFloat.le_trans hxy hyz

/-- `≤` of `Float32` is total on the numbers that are not NaN. -/
theorem le_total {x y : Float32} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x ≤ y ∨ y ≤ x := by
  rw [le_iff_unpack_le, le_iff_unpack_le]
  exact Float.Model.UnpackedFloat.le_total hx hy

/-- On the `Float32` that are not NaN, `x < y` is `¬ y ≤ x`. -/
theorem lt_iff_not_le {x y : Float32} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x < y ↔ ¬ y ≤ x := by
  rw [lt_iff_unpack_lt, le_iff_unpack_le]
  exact Float.Model.UnpackedFloat.lt_iff_not_le hx hy

/-- A NaN is not `≤` any `Float32`. -/
theorem not_le_of_isNaN_left {x : Float32} (y : Float32) (hx : x.isNaN = true) : ¬ x ≤ y := by
  rw [le_iff_unpack_le, Float.Model.UnpackedFloat.le_eq_false_of_isNaN_left _ hx]
  simp

/-- No `Float32` is `≤` a NaN. -/
theorem not_le_of_isNaN_right (x : Float32) {y : Float32} (hy : y.isNaN = true) : ¬ x ≤ y := by
  rw [le_iff_unpack_le, Float.Model.UnpackedFloat.le_eq_false_of_isNaN_right _ hy]
  simp

/-- A NaN is not `<` any `Float32`. -/
theorem not_lt_of_isNaN_left {x : Float32} (y : Float32) (hx : x.isNaN = true) : ¬ x < y := by
  rw [lt_iff_unpack_lt, Float.Model.UnpackedFloat.lt_eq_false_of_isNaN_left _ hx]
  simp

/-- No `Float32` is `<` a NaN. -/
theorem not_lt_of_isNaN_right (x : Float32) {y : Float32} (hy : y.isNaN = true) : ¬ x < y := by
  rw [lt_iff_unpack_lt, Float.Model.UnpackedFloat.lt_eq_false_of_isNaN_right _ hy]
  simp

/-- Two `Float32` are `==` exactly when each is `≤` the other. -/
theorem beq_iff_le_and_le (x y : Float32) : (x == y) = true ↔ x ≤ y ∧ y ≤ x := by
  rw [le_iff_unpack_le, le_iff_unpack_le]
  exact Float.Model.UnpackedFloat.beq_iff_le_and_le _ _

/-- A `Float32` is `==` to itself exactly when it is not NaN. -/
theorem beq_self_eq_not_isNaN (x : Float32) : (x == x) = !x.isNaN := by
  show x.toModel.unpack.beq x.toModel.unpack = _
  rw [Float.Model.UnpackedFloat.beq_self_eq_not_isNaN]
  rfl

/-- The unpacked model of `∞`. -/
theorem unpack_inf : Float32.inf.toModel.unpack = .infinity .positive := by rfl

/-- The unpacked model of `-∞`. -/
theorem unpack_neg_inf : (-Float32.inf).toModel.unpack = .infinity .negative := by rfl

end Float32
