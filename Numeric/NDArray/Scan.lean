/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Fiber
public import Numeric.Properties.NDArray.Fiber

/-!
# Lines along an axis

The line of an array `a` along the axis `k` through a multi-index `j` is the list of the entries of
`a` whose coordinates other than `k` are those of `j` (`NDArray.line`). The cumulative folds of
`Numeric.NDArray.Statistics` fold the prefixes of the lines.

The entries of `a` form `outer` blocks of `a.shape[k]` rows of `inner` entries, and the lines along
`k` are the columns of the blocks (`getElem_line_block`): the code of the cumulative folds
(`Numeric.NDArray.Statistics.Impl`) scans them in place with `Storage.scanBlock`. The properties of
the lines are in `Numeric.Properties.NDArray.Scan`.
-/

public section

universe u v

namespace Numeric

open Shape

theorem blockMid_one {s : Shape} {k : Nat} (hk : k < s.length) : blockMid s k 1 = s[k] := by
  rw [blockMid, List.drop_eq_getElem_cons hk, List.take_succ_cons, List.take_zero, size_cons,
    size_nil, Nat.mul_one]

theorem size_set_eq_block {s : Shape} {k : Nat} (hk : k < s.length) (x : Nat) :
    Shape.size (s.set k x) = blockOuter s k * x * blockInner s k 1 := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte]
  rw [show List.take k s ++ x :: List.drop (k + 1) s = List.take k s ++ [x] ++ List.drop (k + 1) s
    by simp, size_append, size_append]
  simp [blockOuter, blockInner]

namespace NDArray

variable {α : Type u} [Storage α]

theorem inBounds_set_of_lt {j : List Nat} {s : Shape} {k x t : Nat} (hk : k < s.length)
    (h : InBounds j (s.set k x)) (ht : t < s[k]) : InBounds (j.set k t) s := by
  have := h.set_set (n := s[k]) ht
  rwa [List.set_getElem_self] at this

theorem lt_length_of_inBounds_set {j : List Nat} {s : Shape} {k x : Nat} (hk : k < s.length)
    (h : InBounds j (s.set k x)) : k < j.length := by
  rw [h.length_eq, List.length_set]
  exact hk

/-- The entries of `a` along the axis `k` through the multi-index `j`: the list of the
`a[j.set k i]` for `i < a.shape[k]`. Only the coordinates of `j` other than `k` matter. -/
@[expose] def line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) : List α :=
  List.ofFn fun i : Fin (a.shape[k]'hk) => a[j.set k i]'(inBounds_set_of_lt hk hj i.2)

@[simp] theorem length_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) : (a.line k hk j hj).length = a.shape[k]'hk := by
  simp [line]

/-- The shape of a cumulative fold along the axis `k`: one more entry along `k` with
`includeInitial`. -/
@[expose] def cumulativeShape (s : Shape) (k : Nat) (hk : k < s.length) (includeInitial : Bool) : Shape :=
  s.set k (if includeInitial then s[k] + 1 else s[k])

theorem inBounds_set_zero_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) : InBounds (j.set k 0) (s.set k 1) :=
  InBounds.set_set (s := s) (k := k) hj Nat.one_pos

end NDArray

end Numeric
