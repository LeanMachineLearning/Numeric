/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast

/-!
# The multi-indices read by `kron`

`inBounds_kron_left` and `inBounds_kron_right`: the multi-indices of the factors that the entry `j`
of `kron` reads, the quotients and the remainders of `j` by the padded shape of `b`, are valid. The
specification `kron` (`Numeric.NDArray.Products`) and the theorem giving the entries of its code
(`getElem_kronImpl`, `Numeric.Properties.NDArray.Products.Impl`) both use them.
-/

public section

namespace Numeric

open Shape

/-- For a multi-index `j` of the shape of the products `s * t`, the quotients `j / t` form a
multi-index of `s`. -/
theorem inBounds_zipWith_div : {s t : Shape} → {j : List Nat} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) → InBounds (List.zipWith (· / ·) j t) s
  | [], [], [], _, _ => trivial
  | x :: s, y :: t, j :: js, hl, hj => by
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
    exact ⟨(Nat.div_lt_iff_lt_mul hy).2 hj.1, inBounds_zipWith_div (by simpa using hl) hj.2⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => by simp at hj

/-- For a multi-index `j` of the shape of the products `s * t`, the remainders `j % t` form a
multi-index of `t`. -/
theorem inBounds_zipWith_mod_right : {s t : Shape} → {j : List Nat} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) → InBounds (List.zipWith (· % ·) j t) t
  | [], [], [], _, _ => trivial
  | x :: s, y :: t, j :: js, hl, hj => by
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
    exact ⟨Nat.mod_lt _ hy, inBounds_zipWith_mod_right (by simpa using hl) hj.2⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => by simp at hj

/-- A multi-index of a shape padded on the left by `1`s: its leading coordinates are `0`, and the
others form a multi-index of the shape. -/
theorem InBounds.drop_padLeft {s : Shape} {n : Nat} {i : List Nat} (h : InBounds i (padLeft s n)) :
    InBounds (i.drop (n - s.length)) s := by
  have := h.drop (n - s.length)
  simpa [padLeft] using this

namespace NDArray

/-- The multi-index of `a` read by `kron` at `j`: the quotients of `j` by the padded shape of `b`,
without the coordinates of the axes added by the padding. -/
theorem inBounds_kron_left {s t : Shape} {n : Nat} (hs : s.length ≤ n) (ht : t.length ≤ n)
    {j : List Nat} (hj : InBounds j (List.zipWith (· * ·) (padLeft s n) (padLeft t n))) :
    InBounds ((List.zipWith (· / ·) j (padLeft t n)).drop (n - s.length)) s :=
  (inBounds_zipWith_div (by simp only [length_padLeft]; lia) hj).drop_padLeft

/-- The multi-index of `b` read by `kron` at `j`: the remainders of `j` by the padded shape of `b`,
without the coordinates of the axes added by the padding. -/
theorem inBounds_kron_right {s t : Shape} {n : Nat} (hs : s.length ≤ n) (ht : t.length ≤ n)
    {j : List Nat} (hj : InBounds j (List.zipWith (· * ·) (padLeft s n) (padLeft t n))) :
    InBounds ((List.zipWith (· % ·) j (padLeft t n)).drop (n - t.length)) t :=
  (inBounds_zipWith_mod_right (by simp only [length_padLeft]; lia) hj).drop_padLeft

end NDArray

end Numeric
