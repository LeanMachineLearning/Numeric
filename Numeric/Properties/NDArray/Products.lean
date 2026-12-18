/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Products
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.Properties.NDArray.Linalg
public import Numeric.Properties.NDArray.Contraction
public import Numeric.Properties.NDArray.Dims
import all Numeric.NDArray.Products
import all Numeric.NDArray.Dims
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Products`

`dot?`, `inner?` and `vdotCore?` are `tensordotAxes?` with NumPy's axes, or the broadcast product
with a 0-dimensional array (`dot?_eq`, `inner?_eq`, `vdotCore?_eq`); `vdot?` is `vdotCore?` on the
conjugates of the entries of `a` (`vdot?_eq`). Each contracted sum is accumulated from `0` from left
to right, as `Fin.foldl`.
* `isSome_dot?_iff`, `shape_dot?`, `getElem_dot?`: `dot?` succeeds when a factor is
  0-dimensional or the last axis of `a` has the length of the axis `b.ndim - 2` of `b` (its
  second-to-last axis, or its only axis). The entry at `i ++ j` is the sum over `k` of
  `a[i ++ [k]] * b[jₖ]`, `jₖ` being `j` with `k` inserted at the axis `b.ndim - 2`. The special
  cases: `getElem_dot?_vector` (two vectors), `getElem_dot?_vector_right` (an array and a vector),
  `getElem_dot?_matrix` (two matrices: their product), `getElem_dot?_of_ndim_eq_zero_left` and
  `getElem_dot?_of_ndim_eq_zero_right` (a 0-dimensional factor: the broadcast product).
* `isSome_inner?_iff`, `shape_inner?`, `getElem_inner?`: the entry of `inner?` at `i ++ j` is the
  sum over `k` of `a[i ++ [k]] * b[j ++ [k]]`; with a 0-dimensional factor it is `dot?`.
* `isSome_vdotCore?_iff`, `shape_vdotCore?`, `getElem_vdotCore?`: `vdotCore?` succeeds when the
  arrays have the same number of entries, and is the 0-dimensional array of the sum of the products
  of their entries in row-major order.
* `isSome_vdot?_iff`, `shape_vdot?`, `getElem_vdot?`: the same for `vdot?`, with the conjugates of
  the entries of `a`, as NumPy's `vdot`.

`kron` is the broadcast product of the arrays reshaped with interleaved axes, reshaped to the
products of the padded shapes (`kron_eq`): the broadcast never fails (`broadcastShapes_interleave`).
* `shape_kron`: the shape is the product, axis by axis, of the shapes padded on the left by `1`s.
* `getElem_kron`: with `t` the padded shape of `b`, the entry at `j` is `a[j / t] * b[j % t]`,
  axis by axis, without the coordinates of the axes added by the padding.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem dot?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    a.dot? b = if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
      else if b.ndim = 1 then tensordotAxes? a b [-1] [0]
      else tensordotAxes? a b [-1] [-2] := by
  rfl

theorem inner?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    a.inner? b = if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
      else tensordotAxes? a b [-1] [-1] := by
  rfl

theorem vdotCore?_eq [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    a.vdotCore? b = if a.shape.size = b.shape.size then tensordotAxes? a.ravel b.ravel [0] [0]
      else none := by
  rfl

end NDArray

/-! ### `dot`, `inner` and `vdot` -/

theorem normalizeAxis_neg_one {n : Nat} (h : n ≠ 0) : normalizeAxis n (-1) = some (n - 1) := by
  unfold normalizeAxis; simp; lia

theorem normalizeAxis_neg_two {n : Nat} (h : 2 ≤ n) : normalizeAxis n (-2) = some (n - 2) := by
  unfold normalizeAxis; simp; lia

theorem normalizeAxis_zero {n : Nat} (h : n ≠ 0) : normalizeAxis n 0 = some 0 := by
  unfold normalizeAxis; simp; lia

/-- A multi-index of a shape without its last axis, followed by a coordinate of the last axis, is a
multi-index of the shape. -/
theorem InBounds.append_last {s : Shape} (hs : s.length ≠ 0) {i : List Nat}
    (hi : InBounds i s.dropLast) {k : Nat} (hk : k < s.getD (s.length - 1) 0) :
    InBounds (i ++ [k]) s := by
  rw [← List.eraseIdx_length_sub_one] at hi
  have hl : i.length = s.length - 1 := by
    rw [hi.length_eq, List.length_eraseIdx_of_lt (by lia)]
  have h := hi.insertIdx_getD (by lia) hk
  rwa [← hl, List.insertIdx_length_self] at h

namespace NDArray

variable {α : Type u} [Storage α]

/-- With a 0-dimensional factor, `dot?` is the broadcast product. -/
theorem dot?_of_ndim_eq_zero [Add α] [Mul α] [Zero α] {a b : NDArray α}
    (h0 : a.ndim = 0 ∨ b.ndim = 0) : a.dot? b = zipWith? (· * ·) a b := by
  unfold dot?
  simp [h0]

/-- `dot?` of two arrays with at least one axis contracts the last axis of `a` with the axis
`b.ndim - 2` of `b`: its second-to-last axis, or its only axis if `b` is 1-dimensional
(`1 - 2 = 0` in `Nat`). -/
theorem dot?_eq_tensordotAxes? [Add α] [Mul α] [Zero α] {a b : NDArray α} (ha : a.ndim ≠ 0)
    (hb : b.ndim ≠ 0) :
    ∃ y : Int, normalizeAxis b.ndim y = some (b.ndim - 2) ∧
      a.dot? b = a.tensordotAxes? b [-1] [y] := by
  unfold dot?
  by_cases h1 : b.ndim = 1
  · refine ⟨0, by rw [h1, normalizeAxis_zero (by decide)], ?_⟩
    simp [ha, h1]
  · refine ⟨-2, normalizeAxis_neg_two (by lia), ?_⟩
    simp [ha, hb, h1]

/-- A 0-dimensional array `x` broadcasts with any array to its shape. -/
theorem zipWith?_ndim_eq_zero_left {β γ : Type u} [Storage β] [Storage γ] (f : α → β → γ)
    (x : NDArray α) (b : NDArray β) (hx : x.ndim = 0) :
    zipWith? f x b = some (zipWith f x b b.shape (by
      rw [List.eq_nil_of_length_eq_zero hx, broadcastShapes_nil_left])) :=
  zipWith?_eq f x b _

/-- `dot?` succeeds exactly when a factor is 0-dimensional or the last axis of `a` has the length
of the axis `b.ndim - 2` of `b` (its second-to-last axis, or its only axis). -/
theorem isSome_dot?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    (a.dot? b).isSome ↔ a.ndim = 0 ∨ b.ndim = 0 ∨
      a.shape.getD (a.ndim - 1) 0 = b.shape.getD (b.ndim - 2) 0 := by
  by_cases h0 : a.ndim = 0 ∨ b.ndim = 0
  · rw [dot?_of_ndim_eq_zero h0]
    rcases h0 with h0 | h0
    · rw [zipWith?_ndim_eq_zero_left _ _ _ h0]; simp [h0]
    · rw [zipWith?_eq _ _ _ (r := a.shape)
        (by rw [List.eq_nil_of_length_eq_zero h0, broadcastShapes_nil_right])]
      simp [h0]
  · have ha : a.ndim ≠ 0 := fun h => h0 (Or.inl h)
    have hb : b.ndim ≠ 0 := fun h => h0 (Or.inr h)
    obtain ⟨y, hy, e⟩ := dot?_eq_tensordotAxes? ha hb
    rw [e, isSome_tensordotAxes?_singleton_iff]
    constructor
    · rintro ⟨p, q, hp, hq, hs⟩
      rw [normalizeAxis_neg_one ha] at hp
      rw [hy] at hq
      cases hp; cases hq
      exact Or.inr (Or.inr hs)
    · rintro (h | h | h)
      · exact absurd h ha
      · exact absurd h hb
      · exact ⟨_, _, normalizeAxis_neg_one ha, hy, h⟩

/-- The shape of `dot?` with a 0-dimensional first factor: the shape of `b`. -/
theorem shape_dot?_of_ndim_eq_zero_left [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.dot? b = some c) (ha : a.ndim = 0) : c.shape = b.shape := by
  rw [dot?_of_ndim_eq_zero (Or.inl ha), zipWith?_ndim_eq_zero_left _ _ _ ha] at h
  cases h
  rw [shape_zipWith]

/-- The entries of `dot?` with a 0-dimensional first factor: `a[[]] * b[j]`. -/
theorem getElem_dot?_of_ndim_eq_zero_left [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.dot? b = some c) (ha : a.ndim = 0) (j : List Nat) (hj : InBounds j c.shape) :
    c[j] = a[([] : List Nat)]'(by rw [List.eq_nil_of_length_eq_zero ha]; trivial) *
      b[j]'(shape_dot?_of_ndim_eq_zero_left h ha ▸ hj) := by
  rw [dot?_of_ndim_eq_zero (Or.inl ha), zipWith?_ndim_eq_zero_left _ _ _ ha] at h
  cases h
  rw [getElem_zipWith]
  congr 1
  · exact getElem_congr (by rw [List.eq_nil_of_length_eq_zero ha, broadcastIndex_nil]) _
  · exact getElem_congr (broadcastIndex_self (by rwa [shape_zipWith] at hj)) _

/-- The shape of `dot?` with a 0-dimensional second factor: the shape of `a`. -/
theorem shape_dot?_of_ndim_eq_zero_right [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.dot? b = some c) (hb : b.ndim = 0) : c.shape = a.shape := by
  rw [dot?_of_ndim_eq_zero (Or.inr hb), zipWith?_eq _ _ _ (by
    rw [List.eq_nil_of_length_eq_zero hb, broadcastShapes_nil_right])] at h
  cases h
  rw [shape_zipWith]

/-- The entries of `dot?` with a 0-dimensional second factor: `a[j] * b[[]]`. -/
theorem getElem_dot?_of_ndim_eq_zero_right [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.dot? b = some c) (hb : b.ndim = 0) (j : List Nat) (hj : InBounds j c.shape) :
    c[j] = a[j]'(shape_dot?_of_ndim_eq_zero_right h hb ▸ hj) *
      b[([] : List Nat)]'(by rw [List.eq_nil_of_length_eq_zero hb]; trivial) := by
  rw [dot?_of_ndim_eq_zero (Or.inr hb), zipWith?_eq _ _ _ (by
    rw [List.eq_nil_of_length_eq_zero hb, broadcastShapes_nil_right])] at h
  cases h
  rw [getElem_zipWith]
  congr 1
  · exact getElem_congr (broadcastIndex_self (by rwa [shape_zipWith] at hj)) _
  · exact getElem_congr (by rw [List.eq_nil_of_length_eq_zero hb, broadcastIndex_nil]) _

/-- When `dot?` of two arrays with at least one axis succeeds, the contracted axes have the same
length. -/
theorem getD_eq_of_dot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.dot? b = some c)
    (ha : a.ndim ≠ 0) (hb : b.ndim ≠ 0) :
    a.shape.getD (a.ndim - 1) 0 = b.shape.getD (b.ndim - 2) 0 := by
  obtain ⟨y, hy, e⟩ := dot?_eq_tensordotAxes? ha hb
  rw [e] at h
  exact getD_eq_of_tensordotAxes?_singleton h (normalizeAxis_neg_one ha) hy

/-- The shape of `dot?` of two arrays with at least one axis: the axes of `a` but the last, then the
axes of `b` but the axis `b.ndim - 2` (its second-to-last axis, or its only axis). -/
theorem shape_dot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.dot? b = some c)
    (ha : a.ndim ≠ 0) (hb : b.ndim ≠ 0) :
    c.shape = a.shape.dropLast ++ b.shape.eraseIdx (b.ndim - 2) := by
  obtain ⟨y, hy, e⟩ := dot?_eq_tensordotAxes? ha hb
  rw [e] at h
  rw [shape_tensordotAxes?_singleton h (normalizeAxis_neg_one ha) hy]
  simp only [ndim, List.eraseIdx_length_sub_one]

/-- The entries of `dot?` of two arrays with at least one axis, the contracted axes having `n`
entries: the entry at `i ++ j` is `a[i ++ [0]] * b[j₀] + ⋯ + a[i ++ [n-1]] * b[jₙ₋₁]`, accumulated
from `0` from left to right, where `jₖ` is `j` with `k` inserted at the axis `b.ndim - 2`. -/
theorem getElem_dot? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.dot? b = some c)
    (ha : a.ndim ≠ 0) (hb : b.ndim ≠ 0) {i j : List Nat} (hi : InBounds i a.shape.dropLast)
    (hj : InBounds j (b.shape.eraseIdx (b.ndim - 2))) (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (a.shape.getD (a.ndim - 1) 0) (fun acc k =>
      acc + a[i ++ [k.val]]'(hi.append_last ha k.isLt) *
        b[j.insertIdx (b.ndim - 2) k]'(hj.insertIdx_getD (by unfold ndim at hb ⊢; lia)
          (getD_eq_of_dot? h ha hb ▸ k.isLt))) 0 := by
  obtain ⟨y, hy, e⟩ := dot?_eq_tensordotAxes? ha hb
  have h' := h
  rw [e] at h'
  have hil : i.length = a.ndim - 1 := by rw [hi.length_eq, List.length_dropLast]; rfl
  rw [getElem_tensordotAxes?_singleton h' (normalizeAxis_neg_one ha) hy
    (by rw [ndim, List.eraseIdx_length_sub_one]; exact hi) hj hij]
  congr 1
  funext acc k
  congr 2
  exact getElem_congr (List.insertIdx_eq_append_singleton hil _) _

/-- The shape of `dot?` of an array `a` with at least one axis and a vector: the axes of `a` but
the last. -/
theorem shape_dot?_vector_right [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.dot? b = some c) (ha : a.ndim ≠ 0) {n : Nat} (hb : b.shape = [n]) :
    c.shape = a.shape.dropLast := by
  rw [shape_dot? h ha (by simp [ndim, hb])]
  simp [ndim, hb]

/-- `dot?` of an array `a` with at least one axis and a vector `b` of length `n`: the entry at `i`
is `a[i ++ [0]] * b[[0]] + ⋯ + a[i ++ [n-1]] * b[[n-1]]`, accumulated from `0` from left to
right. -/
theorem getElem_dot?_vector_right [Add α] [Mul α] [Zero α] {a b c : NDArray α}
    (h : a.dot? b = some c) (ha : a.ndim ≠ 0) {n : Nat} (hb : b.shape = [n]) (i : List Nat)
    (hi : InBounds i c.shape) :
    c[i] = Fin.foldl n (fun acc k =>
      acc + a[i ++ [k.val]]'(InBounds.append_last ha
          (shape_dot?_vector_right h ha hb ▸ hi) (by
            have := getD_eq_of_dot? h ha (by simp [ndim, hb])
            simp only [hb, ndim] at this
            simp only [ndim] at ha ⊢
            rw [this]; exact k.isLt)) *
        b[[k.val]]'(by rw [hb]; exact ⟨k.isLt, trivial⟩)) 0 := by
  have hb0 : b.ndim ≠ 0 := by simp [ndim, hb]
  have hi' : InBounds i a.shape.dropLast := shape_dot?_vector_right h ha hb ▸ hi
  have e := getElem_dot? h ha hb0 (i := i) (j := []) hi' (by simp [ndim, hb])
    (by rw [List.append_nil]; exact hi)
  rw [getElem_congr (List.append_nil i).symm, e]
  have hn : a.shape.getD (a.ndim - 1) 0 = n := by
    have := getD_eq_of_dot? h ha hb0
    simpa [hb, ndim] using this
  refine Eq.trans ?_ (Fin.foldl_cast hn _ 0)
  congr 1
  funext acc k
  congr 2
  exact getElem_congr (by simp [ndim, hb]; rfl) _

/-- `dot?` of two vectors of the same length `n`: the 0-dimensional array of
`a[[0]] * b[[0]] + ⋯ + a[[n-1]] * b[[n-1]]`, accumulated from `0` from left to right. -/
theorem getElem_dot?_vector [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.dot? b = some c)
    {n : Nat} (ha : a.shape = [n]) (hb : b.shape = [n]) (hc : InBounds [] c.shape) :
    c[([] : List Nat)] = Fin.foldl n (fun acc k =>
      acc + a[[k.val]]'(by rw [ha]; exact ⟨k.isLt, trivial⟩) *
        b[[k.val]]'(by rw [hb]; exact ⟨k.isLt, trivial⟩)) 0 := by
  rw [getElem_dot?_vector_right h (by simp [ndim, ha]) hb [] hc]
  rfl

/-- The shape of `dot?` of two matrices of shapes `[p, n]` and `[n, q]`: `[p, q]`. -/
theorem shape_dot?_matrix [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.dot? b = some c)
    {p n q : Nat} (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) : c.shape = [p, q] := by
  rw [shape_dot? h (by simp [ndim, ha]) (by simp [ndim, hb])]
  simp [ndim, ha, hb]

/-- `dot?` of two matrices of shapes `[p, n]` and `[n, q]` is their product: the entry at `[i, l]`
is `a[[i, 0]] * b[[0, l]] + ⋯ + a[[i, n-1]] * b[[n-1, l]]`, accumulated from `0` from left to
right. -/
theorem getElem_dot?_matrix [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.dot? b = some c)
    {p n q : Nat} (ha : a.shape = [p, n]) (hb : b.shape = [n, q]) (i l : Nat)
    (hil : InBounds [i, l] c.shape) :
    c[[i, l]] = Fin.foldl n (fun acc k =>
      acc + a[[i, k.val]]'(by
          rw [ha]; exact ⟨(shape_dot?_matrix h ha hb ▸ hil).1, k.isLt, trivial⟩) *
        b[[k.val, l]]'(by
          rw [hb]; exact ⟨k.isLt, (shape_dot?_matrix h ha hb ▸ hil).2.1, trivial⟩)) 0 := by
  have ha0 : a.ndim ≠ 0 := by simp [ndim, ha]
  have hb0 : b.ndim ≠ 0 := by simp [ndim, hb]
  have hil' : InBounds [i, l] [p, q] := shape_dot?_matrix h ha hb ▸ hil
  have e := getElem_dot? h ha0 hb0 (i := [i]) (j := [l]) (by rw [ha]; exact ⟨hil'.1, trivial⟩)
    (by simp [ndim, hb]; exact hil'.2.1) hil
  refine e.trans ?_
  have hn : a.shape.getD (a.ndim - 1) 0 = n := by simp [ndim, ha]
  refine Eq.trans ?_ (Fin.foldl_cast hn _ 0)
  congr 1
  funext acc k
  congr 2
  exact getElem_congr (by simp [ndim, hb]; rfl) _

/-! #### `inner` -/

/-- With a 0-dimensional factor, `inner?` is the broadcast product. -/
theorem inner?_of_ndim_eq_zero [Add α] [Mul α] [Zero α] {a b : NDArray α}
    (h0 : a.ndim = 0 ∨ b.ndim = 0) : a.inner? b = zipWith? (· * ·) a b := by
  unfold inner?
  simp [h0]

/-- `inner?` of two arrays with at least one axis contracts their last axes. -/
theorem inner?_eq_tensordotAxes? [Add α] [Mul α] [Zero α] {a b : NDArray α} (ha : a.ndim ≠ 0)
    (hb : b.ndim ≠ 0) : a.inner? b = a.tensordotAxes? b [-1] [-1] := by
  unfold inner?
  simp [ha, hb]

/-- `inner?` succeeds exactly when a factor is 0-dimensional or the last axes have the same
length. -/
theorem isSome_inner?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    (a.inner? b).isSome ↔ a.ndim = 0 ∨ b.ndim = 0 ∨
      a.shape.getD (a.ndim - 1) 0 = b.shape.getD (b.ndim - 1) 0 := by
  by_cases h0 : a.ndim = 0 ∨ b.ndim = 0
  · rw [inner?_of_ndim_eq_zero h0]
    rcases h0 with h0 | h0
    · rw [zipWith?_ndim_eq_zero_left _ _ _ h0]; simp [h0]
    · rw [zipWith?_eq _ _ _ (r := a.shape)
        (by rw [List.eq_nil_of_length_eq_zero h0, broadcastShapes_nil_right])]
      simp [h0]
  · have ha : a.ndim ≠ 0 := fun h => h0 (Or.inl h)
    have hb : b.ndim ≠ 0 := fun h => h0 (Or.inr h)
    rw [inner?_eq_tensordotAxes? ha hb, isSome_tensordotAxes?_singleton_iff]
    constructor
    · rintro ⟨p, q, hp, hq, hs⟩
      rw [normalizeAxis_neg_one ha] at hp
      rw [normalizeAxis_neg_one hb] at hq
      cases hp; cases hq
      exact Or.inr (Or.inr hs)
    · rintro (h | h | h)
      · exact absurd h ha
      · exact absurd h hb
      · exact ⟨_, _, normalizeAxis_neg_one ha, normalizeAxis_neg_one hb, h⟩

/-- `inner?` with a 0-dimensional factor is `dot?`, the broadcast product (`shape_dot?_of_ndim_eq_zero_left`,
`getElem_dot?_of_ndim_eq_zero_left` and their versions on the right). -/
theorem inner?_eq_dot?_of_ndim_eq_zero [Add α] [Mul α] [Zero α] {a b : NDArray α}
    (h0 : a.ndim = 0 ∨ b.ndim = 0) : a.inner? b = a.dot? b := by
  rw [inner?_of_ndim_eq_zero h0, dot?_of_ndim_eq_zero h0]

/-- When `inner?` of two arrays with at least one axis succeeds, their last axes have the same
length. -/
theorem getD_eq_of_inner? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.inner? b = some c)
    (ha : a.ndim ≠ 0) (hb : b.ndim ≠ 0) :
    a.shape.getD (a.ndim - 1) 0 = b.shape.getD (b.ndim - 1) 0 := by
  rw [inner?_eq_tensordotAxes? ha hb] at h
  exact getD_eq_of_tensordotAxes?_singleton h (normalizeAxis_neg_one ha) (normalizeAxis_neg_one hb)

/-- The shape of `inner?` of two arrays with at least one axis: the axes of `a` but the last, then
the axes of `b` but the last. -/
theorem shape_inner? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.inner? b = some c)
    (ha : a.ndim ≠ 0) (hb : b.ndim ≠ 0) : c.shape = a.shape.dropLast ++ b.shape.dropLast := by
  rw [inner?_eq_tensordotAxes? ha hb] at h
  rw [shape_tensordotAxes?_singleton h (normalizeAxis_neg_one ha) (normalizeAxis_neg_one hb)]
  simp only [ndim, List.eraseIdx_length_sub_one]

/-- The entries of `inner?` of two arrays with at least one axis, whose last axes have `n` entries:
the entry at `i ++ j` is `a[i ++ [0]] * b[j ++ [0]] + ⋯ + a[i ++ [n-1]] * b[j ++ [n-1]]`,
accumulated from `0` from left to right. -/
theorem getElem_inner? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.inner? b = some c)
    (ha : a.ndim ≠ 0) (hb : b.ndim ≠ 0) {i j : List Nat} (hi : InBounds i a.shape.dropLast)
    (hj : InBounds j b.shape.dropLast) (hij : InBounds (i ++ j) c.shape) :
    c[i ++ j] = Fin.foldl (a.shape.getD (a.ndim - 1) 0) (fun acc k =>
      acc + a[i ++ [k.val]]'(hi.append_last ha k.isLt) *
        b[j ++ [k.val]]'(hj.append_last hb (getD_eq_of_inner? h ha hb ▸ k.isLt))) 0 := by
  have h' := h
  rw [inner?_eq_tensordotAxes? ha hb] at h'
  have hil : i.length = a.ndim - 1 := by rw [hi.length_eq, List.length_dropLast]; rfl
  have hjl : j.length = b.ndim - 1 := by rw [hj.length_eq, List.length_dropLast]; rfl
  rw [getElem_tensordotAxes?_singleton h' (normalizeAxis_neg_one ha) (normalizeAxis_neg_one hb)
    (by rw [ndim, List.eraseIdx_length_sub_one]; exact hi)
    (by rw [ndim, List.eraseIdx_length_sub_one]; exact hj) hij]
  congr 1
  funext acc k
  congr 2
  · exact getElem_congr (List.insertIdx_eq_append_singleton hil _) _
  · exact getElem_congr (List.insertIdx_eq_append_singleton hjl _) _

/-! #### `vdot` -/

/-- `vdotCore?` succeeds exactly when the arrays have the same number of entries. -/
theorem isSome_vdotCore?_iff [Add α] [Mul α] [Zero α] (a b : NDArray α) :
    (a.vdotCore? b).isSome ↔ a.shape.size = b.shape.size := by
  unfold vdotCore?
  split
  · rename_i hs
    simp only [hs, iff_true]
    rw [isSome_tensordotAxes?_singleton_iff]
    exact ⟨0, 0, normalizeAxis_zero (by simp [ndim]), normalizeAxis_zero (by simp [ndim]),
      by simp [hs]⟩
  · rename_i hs
    simp [hs]

/-- When `vdotCore?` succeeds, the arrays have the same number of entries. -/
theorem size_eq_of_vdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.vdotCore? b = some c) :
    a.shape.size = b.shape.size :=
  (isSome_vdotCore?_iff a b).1 (by simp [h])

/-- The shape of `vdotCore?`: a 0-dimensional array. -/
theorem shape_vdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.vdotCore? b = some c) :
    c.shape = [] := by
  have hs := size_eq_of_vdotCore? h
  unfold vdotCore? at h
  simp only [hs, ↓reduceIte] at h
  rw [shape_tensordotAxes?_singleton h (normalizeAxis_zero (by simp [ndim]))
    (normalizeAxis_zero (by simp [ndim]))]
  simp

/-- The entry of `vdotCore?`: with `n` entries in each array, the sum
`x₀ * y₀ + ⋯ + xₙ₋₁ * yₙ₋₁` of the products of their entries `x` and `y` in row-major order,
accumulated from `0` from left to right. -/
theorem getElem_vdotCore? [Add α] [Mul α] [Zero α] {a b c : NDArray α} (h : a.vdotCore? b = some c)
    (hc : InBounds [] c.shape) :
    c[([] : List Nat)] = Fin.foldl a.shape.size (fun acc k =>
      acc + a.toArray[k.val]'(by simp) *
        b.toArray[k.val]'(by rw [size_toArray, ← size_eq_of_vdotCore? h]; exact k.isLt)) 0 := by
  have hs := size_eq_of_vdotCore? h
  have h' := h
  unfold vdotCore? at h'
  simp only [hs, ↓reduceIte] at h'
  have e := getElem_tensordotAxes?_singleton h' (normalizeAxis_zero (by simp [ndim]))
    (normalizeAxis_zero (by simp [ndim])) (i := []) (j := []) (by simp) (by simp) hc
  refine e.trans ?_
  refine Eq.trans ?_ (Fin.foldl_cast (n := a.ravel.shape.getD 0 0) (by simp) _ 0)
  congr 1
  funext acc k
  congr 2
  · rw [getElem_eq_toArray]
    simp
  · rw [getElem_eq_toArray]
    simp

/-- The shape of `kron`: the products of the lengths of the axes, after padding the shapes on the
left by `1`s to the same number of axes. -/
@[simp] theorem shape_kron [Mul α] (a b : NDArray α) :
    (a.kron b).shape = List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim)) := by
  rfl

/-- `kron` is the broadcast product of `a`, reshaped with axes of length one inserted after each of
its (padded) axes, and `b`, reshaped with axes of length one inserted before each of its (padded)
axes, reshaped to the products of the padded shapes. -/
theorem kron_eq [Mul α] (a b : NDArray α) :
    a.kron b =
      (zipWith (· * ·)
        (a.reshape (interleaveShapes (padLeft a.shape (Nat.max a.ndim b.ndim))
            (List.replicate (padLeft a.shape (Nat.max a.ndim b.ndim)).length 1))
          (by rw [size_interleaveShapes_ones, size_padLeft]))
        (b.reshape (interleaveShapes (List.replicate (padLeft b.shape (Nat.max a.ndim b.ndim)).length 1)
            (padLeft b.shape (Nat.max a.ndim b.ndim)))
          (by rw [size_interleaveShapes_ones_left, size_padLeft]))
        (interleaveShapes (padLeft a.shape (Nat.max a.ndim b.ndim))
          (padLeft b.shape (Nat.max a.ndim b.ndim)))
        (by rw [shape_reshape, shape_reshape]
            exact broadcastShapes_interleave (by simp only [length_padLeft, ndim]; lia))).reshape
      (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
        (padLeft b.shape (Nat.max a.ndim b.ndim)))
      (by rw [shape_zipWith]
          exact (size_interleaveShapes (by simp only [length_padLeft, ndim]; lia)).symm) := by
  rw [kron_eq_kronImpl]
  exact kronImpl_eq a b

/-- The entries of `kron`: with the shapes of `a` and `b` padded on the left by `1`s to the same
number of axes, and `t` the padded shape of `b`, the entry at `j` is `a[j / t] * b[j % t]`
(quotients and remainders taken axis by axis), without the coordinates of the axes added by the
padding. -/
theorem getElem_kron [Mul α] (a b : NDArray α) (j : List Nat) (hj : InBounds j (a.kron b).shape) :
    (a.kron b)[j] =
      a[(List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
          (Nat.max a.ndim b.ndim - a.ndim)]'(inBounds_kron_left (s := a.shape) (t := b.shape) (n := Nat.max a.ndim b.ndim)
            (by simp only [ndim]; lia) (by simp only [ndim]; lia) (by simpa using hj)) *
        b[(List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
          (Nat.max a.ndim b.ndim - b.ndim)]'(inBounds_kron_right (s := a.shape) (t := b.shape) (n := Nat.max a.ndim b.ndim)
            (by simp only [ndim]; lia) (by simp only [ndim]; lia) (by simpa using hj)) := by
  exact getElem_ofFn ..

/-! ### `vdot?` -/

section Vdot

variable [Add α] [Mul α] [Zero α] [Conjugate α]

/-- `vdot?` is `vdotCore?` on the conjugates of the entries of `a`. -/
theorem vdot?_eq (a b : NDArray α) : a.vdot? b = a.conjugate.vdotCore? b := by
  rfl

/-- On a real type, `vdot?` is `vdotCore?`: the conjugation does nothing. -/
theorem vdot?_eq_vdotCore? (a b : NDArray α) (h : Conjugate.isReal α = true) :
    a.vdot? b = a.vdotCore? b := by
  rw [vdot?_eq, conjugate_of_isReal a h]

/-- `vdot?` succeeds exactly when the arrays have the same number of entries. -/
theorem isSome_vdot?_iff (a b : NDArray α) : (a.vdot? b).isSome ↔ a.shape.size = b.shape.size := by
  rw [vdot?_eq, isSome_vdotCore?_iff, shape_conjugate]

/-- When `vdot?` succeeds, the arrays have the same number of entries. -/
theorem size_eq_of_vdot? {a b c : NDArray α} (h : a.vdot? b = some c) :
    a.shape.size = b.shape.size :=
  (isSome_vdot?_iff a b).1 (by simp [h])

/-- The shape of `vdot?`: a 0-dimensional array. -/
theorem shape_vdot? {a b c : NDArray α} (h : a.vdot? b = some c) : c.shape = [] := by
  rw [vdot?_eq] at h
  exact shape_vdotCore? h

/-- The entry of `vdot?`: with `n` entries in each array, the sum
`conj x₀ * y₀ + ⋯ + conj xₙ₋₁ * yₙ₋₁` of the products of the conjugates of the entries `x` of `a`
with the entries `y` of `b` in row-major order, accumulated from `0` from left to right, as NumPy's
`vdot`. -/
theorem getElem_vdot? {a b c : NDArray α} (h : a.vdot? b = some c) (hc : InBounds [] c.shape) :
    c[([] : List Nat)] = Fin.foldl a.shape.size (fun acc k =>
      acc + Conjugate.conj (a.toArray[k.val]'(by simp)) *
        b.toArray[k.val]'(by rw [size_toArray, ← size_eq_of_vdot? h]; exact k.isLt)) 0 := by
  rw [vdot?_eq] at h
  cases hr : Conjugate.isReal α
  · rw [conjugate_of_not_isReal a hr, mapSame_eq_map] at h
    rw [getElem_vdotCore? h hc]
    simp only [toArray_map, Array.getElem_map]
    rfl
  · rw [conjugate_of_isReal a hr] at h
    rw [getElem_vdotCore? h hc]
    simp only [Conjugate.conj_of_isReal hr]

end Vdot

end NDArray

end Numeric
