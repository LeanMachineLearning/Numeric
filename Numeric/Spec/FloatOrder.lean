/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

/-!
# The order of floating-point numbers

Core defines the comparisons of `Float` and `Float32` through a logical model (`Float.Model`,
`Float32.Model`): `≤`, `<`, `==` and `isNaN` unpack the numbers into
`Float.Model.UnpackedFloat` (NaN, a signed infinity, a signed zero, or a signed finite number) and
compare them by case analysis (`Float.Model.UnpackedFloat.compare`). The compiled code calls C, which
computes the same results. From that model this file proves the order laws of IEEE 754:

* `Float.le_trans`: `≤` is transitive;
* `Float.le_total`: `≤` is total on the numbers that are not NaN;
* `Float.lt_iff_not_le`: on these, `x < y` is `¬ y ≤ x`;
* `Float.not_le_of_isNaN_left`, `Float.not_le_of_isNaN_right`, `Float.not_lt_of_isNaN_left`,
  `Float.not_lt_of_isNaN_right`: a NaN is comparable with nothing;
* `Float.beq_self`: `x == x` is false exactly for NaN;
* `Float.beq_iff_le_and_le`: `x == y` exactly when `x ≤ y` and `y ≤ x`.

The same theorems hold for `Float32` (`Float32.le_trans`, …).

`LawfulNaNOrder α` collects these laws, a NaN being an element `x` with `(x == x) = false`. Its
instances are `Float`, `Float32`, and the integer types and `Bool`, which have no NaN
(`LawfulNaNOrder.ofLinearOrder`); `Numeric.Spec.NDArray.Statistics` adds `Complex Float` and
`Complex Float32` with NumPy's lexicographic order (`LawfulNaNOrder.complex`). It is the hypothesis of the theorems on the order of the results of
`max`, `argmax` and their variants. Derived laws: `LawfulNaNOrder.le_refl`, `lt_irrefl`, `lt_asymm`,
`le_of_lt`, `not_lt_iff_le`, `lt_of_lt_of_le`, `lt_of_le_of_lt`, `lt_trans`, `lt_or_lt`.

`LawfulSortOrder Float` and `LawfulSortOrder Float32` (in `Numeric.NDArray.Sort`) follow from
`Float.le_trans` and `Float.le_total`.
-/

@[expose] public section

universe u

namespace Numeric

namespace UnpackedFloat

open Float.Model (UnpackedFloat)
open Float.Model.UnpackedFloat (Sign)

/-- The lexicographic comparison of exponents and mantissas, as a disjunction. -/
theorem isLE_lex {e₁ e₂ : Int} {m₁ m₂ : Nat} :
    ((compare e₁ e₂).then (compare m₁ m₂)).isLE ↔ e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ ≤ m₂) := by
  rw [Ordering.isLE_then_iff_or, Int.compare_eq_lt, Int.compare_eq_eq, Nat.isLE_compare]

/-- Swapping a lexicographic comparison of exponents and mantissas swaps its arguments. -/
theorem swap_lex {e₁ e₂ : Int} {m₁ m₂ : Nat} :
    ((compare e₁ e₂).then (compare m₁ m₂)).swap = (compare e₂ e₁).then (compare m₂ m₁) := by
  rw [Ordering.swap_then, Int.compare_swap, Nat.compare_swap]

/-- The comparison of signs: negative before positive. -/
@[simp] theorem compare_sign (s t : Sign) : compare s t = match s, t with
    | .negative, .negative => .eq
    | .negative, .positive => .lt
    | .positive, .negative => .gt
    | .positive, .positive => .eq := by
  cases s <;> cases t <;> rfl

/-- Comparing the other way swaps the result. -/
theorem compare_swap (a b : UnpackedFloat) : b.compare a = (a.compare b).map Ordering.swap := by
  rcases a with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₁, e₁, _⟩ <;>
    rcases b with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₂, e₂, _⟩ <;>
    simp [UnpackedFloat.compare, swap_lex]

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

/-- `≤` of unpacked floats is transitive. -/
theorem le_trans {a b c : UnpackedFloat} (hab : a.le b = true) (hbc : b.le c = true) :
    a.le c = true := by
  rcases a with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₁, e₁, _⟩ <;>
    rcases b with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₂, e₂, _⟩ <;>
    rcases c with ⟨_ | _⟩ | _ | ⟨_ | _⟩ | ⟨_ | _, m₃, e₃, _⟩ <;>
    simp_all [UnpackedFloat.le, UnpackedFloat.compare, swap_lex, isLE_lex] <;> lia

/-- `≤` of unpacked floats is total on the numbers that are not NaN. -/
theorem le_total {a b : UnpackedFloat} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    a.le b = true ∨ b.le a = true := by
  simp only [UnpackedFloat.le, compare_swap a b]
  cases hc : a.compare b with
  | none => simp [compare_eq_none_iff, ha, hb] at hc
  | some o => cases o <;> simp

/-- On the numbers that are not NaN, `a < b` is `¬ b ≤ a`. -/
theorem lt_iff_not_le {a b : UnpackedFloat} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    a.lt b = true ↔ ¬ b.le a = true := by
  simp only [UnpackedFloat.lt, UnpackedFloat.le, compare_swap a b]
  cases hc : a.compare b with
  | none => simp [compare_eq_none_iff, ha, hb] at hc
  | some o => cases o <;> simp

/-- A NaN is not `≤` anything. -/
theorem le_of_isNaN_left {a : UnpackedFloat} (b : UnpackedFloat) (ha : a.isNaN = true) :
    a.le b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inl ha)
  simp [UnpackedFloat.le, this]

/-- Nothing is `≤` a NaN. -/
theorem le_of_isNaN_right (a : UnpackedFloat) {b : UnpackedFloat} (hb : b.isNaN = true) :
    a.le b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inr hb)
  simp [UnpackedFloat.le, this]

/-- A NaN is not `<` anything. -/
theorem lt_of_isNaN_left {a : UnpackedFloat} (b : UnpackedFloat) (ha : a.isNaN = true) :
    a.lt b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inl ha)
  simp [UnpackedFloat.lt, this]

/-- Nothing is `<` a NaN. -/
theorem lt_of_isNaN_right (a : UnpackedFloat) {b : UnpackedFloat} (hb : b.isNaN = true) :
    a.lt b = false := by
  have : a.compare b = none := (compare_eq_none_iff a b).2 (.inr hb)
  simp [UnpackedFloat.lt, this]

/-- An unpacked float is `==` to itself exactly when it is not NaN. -/
theorem beq_self (a : UnpackedFloat) : a.beq a = !a.isNaN := by
  cases h : a.isNaN
  · simp [UnpackedFloat.beq, compare_self a h]
  · have : a.compare a = none := (compare_eq_none_iff a a).2 (.inl h)
    simp [UnpackedFloat.beq, this]

/-- Two unpacked floats are `==` exactly when each is `≤` the other. -/
theorem beq_iff_le_and_le (a b : UnpackedFloat) :
    a.beq b = true ↔ a.le b = true ∧ b.le a = true := by
  simp only [UnpackedFloat.beq, UnpackedFloat.le, compare_swap a b]
  cases a.compare b with
  | none => simp
  | some o => cases o <;> simp

end UnpackedFloat

/-! ### `Float` -/

namespace Float

/-- `x ≤ y` on floats is `≤` of their unpacked models. -/
theorem le_iff (x y : _root_.Float) : x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  show decide (x.toModel ≤ y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- `x < y` on floats is `<` of their unpacked models. -/
theorem lt_iff (x y : _root_.Float) : x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true := by
  show decide (x.toModel < y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- A float is NaN when its unpacked model is. -/
theorem isNaN_eq (x : _root_.Float) : x.isNaN = x.toModel.unpack.isNaN := by rfl

/-- `≤` of floats is transitive. -/
theorem le_trans {x y z : _root_.Float} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_iff] at *
  exact UnpackedFloat.le_trans hxy hyz

/-- `≤` of floats is total on the numbers that are not NaN. -/
theorem le_total {x y : _root_.Float} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x ≤ y ∨ y ≤ x := by
  rw [le_iff, le_iff]
  exact UnpackedFloat.le_total hx hy

/-- On the floats that are not NaN, `x < y` is `¬ y ≤ x`. -/
theorem lt_iff_not_le {x y : _root_.Float} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x < y ↔ ¬ y ≤ x := by
  rw [lt_iff, le_iff]
  exact UnpackedFloat.lt_iff_not_le hx hy

/-- A NaN is not `≤` any float. -/
theorem not_le_of_isNaN_left {x : _root_.Float} (y : _root_.Float) (hx : x.isNaN = true) :
    ¬ x ≤ y := by
  rw [le_iff, UnpackedFloat.le_of_isNaN_left _ hx]
  simp

/-- No float is `≤` a NaN. -/
theorem not_le_of_isNaN_right (x : _root_.Float) {y : _root_.Float} (hy : y.isNaN = true) :
    ¬ x ≤ y := by
  rw [le_iff, UnpackedFloat.le_of_isNaN_right _ hy]
  simp

/-- A NaN is not `<` any float. -/
theorem not_lt_of_isNaN_left {x : _root_.Float} (y : _root_.Float) (hx : x.isNaN = true) :
    ¬ x < y := by
  rw [lt_iff, UnpackedFloat.lt_of_isNaN_left _ hx]
  simp

/-- No float is `<` a NaN. -/
theorem not_lt_of_isNaN_right (x : _root_.Float) {y : _root_.Float} (hy : y.isNaN = true) :
    ¬ x < y := by
  rw [lt_iff, UnpackedFloat.lt_of_isNaN_right _ hy]
  simp

/-- Two floats are `==` exactly when each is `≤` the other. -/
theorem beq_iff_le_and_le (x y : _root_.Float) : (x == y) = true ↔ x ≤ y ∧ y ≤ x := by
  rw [le_iff, le_iff]
  exact UnpackedFloat.beq_iff_le_and_le _ _

/-- A float is `==` to itself exactly when it is not NaN. -/
theorem beq_self (x : _root_.Float) : (x == x) = !x.isNaN := by
  show x.toModel.unpack.beq x.toModel.unpack = _
  rw [UnpackedFloat.beq_self]
  rfl

end Float

/-! ### `Float32` -/

namespace Float32

/-- `x ≤ y` on `Float32` is `≤` of their unpacked models. -/
theorem le_iff (x y : _root_.Float32) : x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  show decide (x.toModel ≤ y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- `x < y` on `Float32` is `<` of their unpacked models. -/
theorem lt_iff (x y : _root_.Float32) : x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true := by
  show decide (x.toModel < y.toModel) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- A `Float32` is NaN when its unpacked model is. -/
theorem isNaN_eq (x : _root_.Float32) : x.isNaN = x.toModel.unpack.isNaN := by rfl

/-- `≤` of `Float32` is transitive. -/
theorem le_trans {x y z : _root_.Float32} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_iff] at *
  exact UnpackedFloat.le_trans hxy hyz

/-- `≤` of `Float32` is total on the numbers that are not NaN. -/
theorem le_total {x y : _root_.Float32} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x ≤ y ∨ y ≤ x := by
  rw [le_iff, le_iff]
  exact UnpackedFloat.le_total hx hy

/-- On the `Float32` that are not NaN, `x < y` is `¬ y ≤ x`. -/
theorem lt_iff_not_le {x y : _root_.Float32} (hx : x.isNaN = false) (hy : y.isNaN = false) :
    x < y ↔ ¬ y ≤ x := by
  rw [lt_iff, le_iff]
  exact UnpackedFloat.lt_iff_not_le hx hy

/-- A NaN is not `≤` anything. -/
theorem not_le_of_isNaN_left {x : _root_.Float32} (y : _root_.Float32) (hx : x.isNaN = true) :
    ¬ x ≤ y := by
  rw [le_iff, UnpackedFloat.le_of_isNaN_left _ hx]
  simp

/-- Nothing is `≤` a NaN. -/
theorem not_le_of_isNaN_right (x : _root_.Float32) {y : _root_.Float32} (hy : y.isNaN = true) :
    ¬ x ≤ y := by
  rw [le_iff, UnpackedFloat.le_of_isNaN_right _ hy]
  simp

/-- A NaN is not `<` anything. -/
theorem not_lt_of_isNaN_left {x : _root_.Float32} (y : _root_.Float32) (hx : x.isNaN = true) :
    ¬ x < y := by
  rw [lt_iff, UnpackedFloat.lt_of_isNaN_left _ hx]
  simp

/-- Nothing is `<` a NaN. -/
theorem not_lt_of_isNaN_right (x : _root_.Float32) {y : _root_.Float32} (hy : y.isNaN = true) :
    ¬ x < y := by
  rw [lt_iff, UnpackedFloat.lt_of_isNaN_right _ hy]
  simp

/-- Two `Float32` are `==` exactly when each is `≤` the other. -/
theorem beq_iff_le_and_le (x y : _root_.Float32) : (x == y) = true ↔ x ≤ y ∧ y ≤ x := by
  rw [le_iff, le_iff]
  exact UnpackedFloat.beq_iff_le_and_le _ _

/-- A `Float32` is `==` to itself exactly when it is not NaN. -/
theorem beq_self (x : _root_.Float32) : (x == x) = !x.isNaN := by
  show x.toModel.unpack.beq x.toModel.unpack = _
  rw [UnpackedFloat.beq_self]
  rfl

end Float32

/-! ### Orders with NaNs -/

/-- The order laws of a type whose NaNs are the elements `x` with `(x == x) = false`: `≤` is
transitive; on the elements that are not NaN it is total and `x < y` is `¬ y ≤ x`; a NaN is
comparable with nothing. These are the laws of IEEE 754. Instances: `Float`, `Float32`, and the
integer types and `Bool`, which have no NaN. -/
class LawfulNaNOrder (α : Type u) [LE α] [LT α] [BEq α] : Prop where
  le_trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z
  le_total : ∀ {x y : α}, (x == x) = true → (y == y) = true → x ≤ y ∨ y ≤ x
  lt_iff_not_le : ∀ {x y : α}, (x == x) = true → (y == y) = true → (x < y ↔ ¬ y ≤ x)
  not_le_of_nan_left : ∀ {x y : α}, (x == x) = false → ¬ x ≤ y
  not_le_of_nan_right : ∀ {x y : α}, (y == y) = false → ¬ x ≤ y
  not_lt_of_nan_left : ∀ {x y : α}, (x == x) = false → ¬ x < y
  not_lt_of_nan_right : ∀ {x y : α}, (y == y) = false → ¬ x < y

namespace LawfulNaNOrder

/-- A linear order whose `==` is reflexive satisfies the laws, without NaN. -/
theorem ofLinearOrder (α : Type u) [LE α] [LT α] [BEq α] [ReflBEq α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] : LawfulNaNOrder α where
  le_trans := Std.le_trans
  le_total _ _ := Std.le_total
  lt_iff_not_le _ _ := Std.not_le.symm
  not_le_of_nan_left h := by simp at h
  not_le_of_nan_right h := by simp at h
  not_lt_of_nan_left h := by simp at h
  not_lt_of_nan_right h := by simp at h

variable {α : Type u} [LE α] [LT α] [BEq α] [LawfulNaNOrder α] {x y z : α}

/-- Only an element that is not NaN can be `≤` another one. -/
theorem beq_self_of_le_left (h : x ≤ y) : (x == x) = true := by
  cases hx : x == x
  · exact absurd h (not_le_of_nan_left hx)
  · rfl

/-- Only an element that is not NaN can be `≥` another one. -/
theorem beq_self_of_le_right (h : x ≤ y) : (y == y) = true := by
  cases hy : y == y
  · exact absurd h (not_le_of_nan_right hy)
  · rfl

/-- Only an element that is not NaN can be `<` another one. -/
theorem beq_self_of_lt_left (h : x < y) : (x == x) = true := by
  cases hx : x == x
  · exact absurd h (not_lt_of_nan_left hx)
  · rfl

/-- Only an element that is not NaN can be `>` another one. -/
theorem beq_self_of_lt_right (h : x < y) : (y == y) = true := by
  cases hy : y == y
  · exact absurd h (not_lt_of_nan_right hy)
  · rfl

/-- An element that is not NaN is `≤` itself. -/
theorem le_refl (hx : (x == x) = true) : x ≤ x := (le_total hx hx).elim id id

/-- No element is `<` itself. -/
theorem lt_irrefl (x : α) : ¬ x < x := fun h =>
  (lt_iff_not_le (beq_self_of_lt_left h) (beq_self_of_lt_left h)).1 h
    (le_refl (beq_self_of_lt_left h))

/-- If `x < y`, then `y ≤ x` fails. -/
theorem not_le_of_lt (h : x < y) : ¬ y ≤ x :=
  (lt_iff_not_le (beq_self_of_lt_left h) (beq_self_of_lt_right h)).1 h

/-- `x < y` implies `x ≤ y`. -/
theorem le_of_lt (h : x < y) : x ≤ y :=
  (le_total (beq_self_of_lt_left h) (beq_self_of_lt_right h)).resolve_right (not_le_of_lt h)

/-- On the elements that are not NaN, `¬ x < y` is `y ≤ x`. -/
theorem not_lt_iff_le (hx : (x == x) = true) (hy : (y == y) = true) : ¬ x < y ↔ y ≤ x := by
  rw [lt_iff_not_le hx hy]
  exact ⟨fun h => Classical.byContradiction h, fun h h' => h' h⟩

/-- `x < y` and `y < x` cannot both hold. -/
theorem lt_asymm (h : x < y) : ¬ y < x := fun h' => by
  have hx := beq_self_of_lt_left h
  have hy := beq_self_of_lt_right h
  exact (lt_iff_not_le hx hy).1 h ((le_total hy hx).resolve_right ((lt_iff_not_le hy hx).1 h'))

/-- `x < y ≤ z` implies `x < z`. -/
theorem lt_of_lt_of_le (h₁ : x < y) (h₂ : y ≤ z) : x < z := by
  have hx := beq_self_of_lt_left h₁
  have hz := beq_self_of_le_right h₂
  exact (lt_iff_not_le hx hz).2 fun h₃ =>
    (lt_iff_not_le hx (beq_self_of_lt_right h₁)).1 h₁ (le_trans h₂ h₃)

/-- `x ≤ y < z` implies `x < z`. -/
theorem lt_of_le_of_lt (h₁ : x ≤ y) (h₂ : y < z) : x < z := by
  have hx := beq_self_of_le_left h₁
  have hz := beq_self_of_lt_right h₂
  exact (lt_iff_not_le hx hz).2 fun h₃ =>
    (lt_iff_not_le (beq_self_of_lt_left h₂) hz).1 h₂ (le_trans h₃ h₁)

/-- `<` is transitive. -/
theorem lt_trans (h₁ : x < y) (h₂ : y < z) : x < z := by
  have hy := beq_self_of_lt_left h₂
  have hz := beq_self_of_lt_right h₂
  exact lt_of_lt_of_le h₁ ((le_total hy hz).resolve_right ((lt_iff_not_le hy hz).1 h₂))

/-- If `x < y`, every `z` that is not NaN is above `x` or below `y`. -/
theorem lt_or_lt (h : x < y) (hz : (z == z) = true) : x < z ∨ z < y := by
  have hx := beq_self_of_lt_left h
  by_cases hxz : x < z
  · exact .inl hxz
  · have hzx : z ≤ x := Classical.byContradiction fun h' => hxz ((lt_iff_not_le hx hz).2 h')
    exact .inr (lt_of_le_of_lt hzx h)

end LawfulNaNOrder

/-- The order laws of `Float`, NaN being the floats `x` with `(x == x) = false`. -/
instance : LawfulNaNOrder _root_.Float where
  le_trans := Float.le_trans
  le_total hx hy := Float.le_total (by simpa [Float.beq_self] using hx)
    (by simpa [Float.beq_self] using hy)
  lt_iff_not_le hx hy := Float.lt_iff_not_le (by simpa [Float.beq_self] using hx)
    (by simpa [Float.beq_self] using hy)
  not_le_of_nan_left hx := Float.not_le_of_isNaN_left _ (by simpa [Float.beq_self] using hx)
  not_le_of_nan_right hy := Float.not_le_of_isNaN_right _ (by simpa [Float.beq_self] using hy)
  not_lt_of_nan_left hx := Float.not_lt_of_isNaN_left _ (by simpa [Float.beq_self] using hx)
  not_lt_of_nan_right hy := Float.not_lt_of_isNaN_right _ (by simpa [Float.beq_self] using hy)

/-- The order laws of `Float32`, NaN being the floats `x` with `(x == x) = false`. -/
instance : LawfulNaNOrder _root_.Float32 where
  le_trans := Float32.le_trans
  le_total hx hy := Float32.le_total (by simpa [Float32.beq_self] using hx)
    (by simpa [Float32.beq_self] using hy)
  lt_iff_not_le hx hy := Float32.lt_iff_not_le (by simpa [Float32.beq_self] using hx)
    (by simpa [Float32.beq_self] using hy)
  not_le_of_nan_left hx := Float32.not_le_of_isNaN_left _ (by simpa [Float32.beq_self] using hx)
  not_le_of_nan_right hy := Float32.not_le_of_isNaN_right _ (by simpa [Float32.beq_self] using hy)
  not_lt_of_nan_left hx := Float32.not_lt_of_isNaN_left _ (by simpa [Float32.beq_self] using hx)
  not_lt_of_nan_right hy := Float32.not_lt_of_isNaN_right _ (by simpa [Float32.beq_self] using hy)

/-! The integer types are linearly ordered and have no NaN. -/

instance : LawfulNaNOrder Nat := .ofLinearOrder Nat
instance : LawfulNaNOrder Int := .ofLinearOrder Int
instance : LawfulNaNOrder Int8 := .ofLinearOrder Int8
instance : LawfulNaNOrder Int16 := .ofLinearOrder Int16
instance : LawfulNaNOrder Int32 := .ofLinearOrder Int32
instance : LawfulNaNOrder Int64 := .ofLinearOrder Int64
instance : LawfulNaNOrder UInt8 := .ofLinearOrder UInt8
instance : LawfulNaNOrder UInt16 := .ofLinearOrder UInt16
instance : LawfulNaNOrder UInt32 := .ofLinearOrder UInt32
instance : LawfulNaNOrder UInt64 := .ofLinearOrder UInt64

/-- `Bool`, ordered by `false < true`, has no NaN. -/
instance : LawfulNaNOrder Bool where
  le_trans := by decide
  le_total := by decide
  lt_iff_not_le := by decide
  not_le_of_nan_left := by decide
  not_le_of_nan_right := by decide
  not_lt_of_nan_left := by decide
  not_lt_of_nan_right := by decide

end Numeric
