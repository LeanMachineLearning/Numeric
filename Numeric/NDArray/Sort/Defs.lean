/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Join

/-!
# Lanes

A *lane* of an array along `axis` is the list of its entries whose coordinates outside `axis` are
fixed (`NDArray.lane`). The specifications of `Numeric.NDArray.Sort` read their entries from the
lanes, and so does `mapLanesImpl`, the code of `mapLanes` (`Numeric.NDArray.Sort.Impl`).
-/

public section

universe u

namespace Numeric

open Shape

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
