/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Float

/-!
# NaN-aware orders

The order laws of `Float` and `Float32`, proved from core's model of floats, are in
`Numeric.ForLean.Float`: `≤` is transitive (`Numeric.Float.le_trans`), total on the numbers that
are not NaN (`Float.le_total`), on which `x < y` is `¬ y ≤ x` (`Float.lt_iff_not_le`); a NaN is
comparable with nothing; `x == x` is false exactly for NaN (`Float.beq_self_eq_not_isNaN`). The
same holds for `Float32`.

`LawfulNaNOrder α` collects these laws, a NaN being an element `x` with `(x == x) = false`. Its
instances are `Float`, `Float32`, and the integer types and `Bool`, which have no NaN
(`LawfulNaNOrder.ofLinearOrder`); `Numeric.Spec.NDArray.Statistics` adds `Complex Float` and
`Complex Float32` with NumPy's lexicographic order (`LawfulNaNOrder.complex`). It is the hypothesis of the theorems on the order of the results of
`max`, `argmax` and their variants. Derived laws: `LawfulNaNOrder.le_refl`, `lt_irrefl`, `lt_asymm`,
`le_of_lt`, `not_lt_iff_le`, `lt_of_lt_of_le`, `lt_of_le_of_lt`, `lt_trans`, `lt_or_lt`.

`LawfulSortOrder Float` and `LawfulSortOrder Float32` (in `Numeric.NDArray.Sort`) follow from
`Numeric.Float.le_trans` and `Float.le_total`.
-/

@[expose] public section

universe u

namespace Numeric

/-! ### `Float` -/

/-! ### `Float32` -/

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
  le_total hx hy := Float.le_total (by simpa [Float.beq_self_eq_not_isNaN] using hx)
    (by simpa [Float.beq_self_eq_not_isNaN] using hy)
  lt_iff_not_le hx hy := Float.lt_iff_not_le (by simpa [Float.beq_self_eq_not_isNaN] using hx)
    (by simpa [Float.beq_self_eq_not_isNaN] using hy)
  not_le_of_nan_left hx := Float.not_le_of_isNaN_left _ (by
    simpa [Float.beq_self_eq_not_isNaN] using hx)
  not_le_of_nan_right hy := Float.not_le_of_isNaN_right _ (by
    simpa [Float.beq_self_eq_not_isNaN] using hy)
  not_lt_of_nan_left hx := Float.not_lt_of_isNaN_left _ (by
    simpa [Float.beq_self_eq_not_isNaN] using hx)
  not_lt_of_nan_right hy := Float.not_lt_of_isNaN_right _ (by
    simpa [Float.beq_self_eq_not_isNaN] using hy)

/-- The order laws of `Float32`, NaN being the floats `x` with `(x == x) = false`. -/
instance : LawfulNaNOrder _root_.Float32 where
  le_trans := Float32.le_trans
  le_total hx hy := Float32.le_total (by simpa [Float32.beq_self_eq_not_isNaN] using hx)
    (by simpa [Float32.beq_self_eq_not_isNaN] using hy)
  lt_iff_not_le hx hy := Float32.lt_iff_not_le (by simpa [Float32.beq_self_eq_not_isNaN] using hx)
    (by simpa [Float32.beq_self_eq_not_isNaN] using hy)
  not_le_of_nan_left hx := Float32.not_le_of_isNaN_left _ (by
    simpa [Float32.beq_self_eq_not_isNaN] using hx)
  not_le_of_nan_right hy := Float32.not_le_of_isNaN_right _ (by
    simpa [Float32.beq_self_eq_not_isNaN] using hy)
  not_lt_of_nan_left hx := Float32.not_lt_of_isNaN_left _ (by
    simpa [Float32.beq_self_eq_not_isNaN] using hx)
  not_lt_of_nan_right hy := Float32.not_lt_of_isNaN_right _ (by
    simpa [Float32.beq_self_eq_not_isNaN] using hy)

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
