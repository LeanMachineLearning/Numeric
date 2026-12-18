/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Scan
import all Numeric.NDArray.Scan
public import Numeric.Properties.NDArray.Fiber

/-!
# Properties of `Numeric.NDArray.Scan`

* `getElem_line`: the entry `i` of the line through `j` is the entry of `a` at `j.set k i`;
  `getElem_line_block`: it is the entry `(o * a.shape[k] + i) * inner + r` of the buffer of `a`,
  where `o` and `r` are the positions of the coordinates of `j` before and after `k`.
* `getElem_toArray_withInitialRows`: the entries of the buffer with a row of `init` at the start of
  each block.
* `foldFirstList_take_succ`: the fold of a nonempty prefix of a list.
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem getElem_line (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) (i : Nat) (hi : i < (a.line k hk j hj).length) :
    (a.line k hk j hj)[i] =
      a[j.set k i]'(inBounds_set_of_lt hk hj (by simpa using hi)) := by
  simp [line]

theorem line_congr (a : NDArray α) (k : Nat) (hk : k < a.ndim) {j j' : List Nat} (hjj : j = j')
    (hj : InBounds j (a.shape.set k 1)) : a.line k hk j hj = a.line k hk j' (hjj ▸ hj) := by
  subst hjj; rfl

theorem getElem_lt_of_cumulativeShape {s : Shape} {k : Nat} {hk : k < s.length}
    {includeInitial : Bool} {j : List Nat}
    (hj : InBounds j (cumulativeShape s k hk includeInitial)) :
    j[k]'(lt_length_of_inBounds_set hk hj) + (if includeInitial then 0 else 1) < s[k] + 1 := by
  have := hj.getElem_lt k (lt_length_of_inBounds_set hk hj)
  simp only [cumulativeShape, List.getElem_set_self] at this
  split <;> simp_all <;> lia

theorem eq_take_append_getElem_drop {l : List Nat} {k : Nat} (hk : k < l.length) :
    l = l.take k ++ [l[k]] ++ l.drop (k + 1) := by
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk,
    List.take_append_drop]

theorem inBounds_set_parts {s : Shape} {k x : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j (s.set k x)) :
    InBounds (j.take k) (s.take k) ∧ InBounds (j.drop (k + 1)) (s.drop (k + 1)) := by
  have hjk := lt_length_of_inBounds_set hk hj
  have hl := hj.length_eq
  rw [List.length_set] at hl
  rw [List.set_eq_take_append_singleton_append_drop hk, eq_take_append_getElem_drop hjk] at hj
  exact ⟨(hj.append_left (by simp; lia)).append_left (by simp; lia), hj.append_right (by simp; lia)⟩

/-- The position of a multi-index of `s.set k x`: its coordinates before `k`, at `k` and after `k`
are those of entry `j[k]` of row of a block, viewing `s.set k x` as blocks of `x` rows. -/
theorem flatIndex_set_block {s : Shape} {k : Nat} (hk : k < s.length) (x : Nat) {j : List Nat}
    (hj : InBounds j (s.set k x)) :
    flatIndex (s.set k x) j =
      (flatIndex (s.take k) (j.take k) * x + j[k]'(lt_length_of_inBounds_set hk hj)) *
        blockInner s k 1 + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  have hjk := lt_length_of_inBounds_set hk hj
  have hl := hj.length_eq
  rw [List.length_set] at hl
  conv => lhs; rw [List.set_eq_take_append_singleton_append_drop hk, eq_take_append_getElem_drop hjk]
  rw [flatIndex_append (by simp; lia), flatIndex_append (by simp; lia)]
  simp [blockInner]

/-- The position of a multi-index of `s`, viewing `s` as blocks of `s[k]` rows. -/
theorem flatIndex_eq_block_one {s : Shape} {k : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j s) :
    flatIndex s j = (flatIndex (s.take k) (j.take k) * s[k] + j[k]'(by rw [hj.length_eq]; exact hk)) *
      blockInner s k 1 + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  have hl := hj.length_eq
  have hjk : k < j.length := by lia
  conv => lhs; arg 1; rw [eq_take_append_getElem_drop hk]
  conv => lhs; arg 2; rw [eq_take_append_getElem_drop hjk]
  rw [flatIndex_append (by simp; lia), flatIndex_append (by simp; lia)]
  simp [blockInner]

theorem getElem_line_block (a : NDArray α) (k : Nat) (hk : k < a.ndim) (j : List Nat)
    (hj : InBounds j (a.shape.set k 1)) (r : Nat) (hr : r < (a.line k hk j hj).length) :
    (a.line k hk j hj)[r] =
      a.toArray[(flatIndex (a.shape.take k) (j.take k) * a.shape[k] + r) * blockInner a.shape k 1 +
        flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))]'(by
          have hp := inBounds_set_parts hk hj
          rw [size_toArray, size_eq_block a.shape k 1, blockMid_one hk]
          exact Nat.mul_add_mul_add_lt_mul_mul (flatIndex_lt hp.1) (by simpa using hr) (flatIndex_lt hp.2)) := by
  have hr' : r < a.shape[k] := by simpa using hr
  rw [getElem_line, getElem_eq_toArray]
  have hjr : InBounds (j.set k r) a.shape := inBounds_set_of_lt hk hj hr'
  have e := flatIndex_eq_block_one hk hjr
  have hjk : k < j.length := lt_length_of_inBounds_set hk hj
  have e1 : (j.set k r).take k = j.take k := by
    rw [List.take_set, List.set_eq_of_length_le (by rw [List.length_take]; exact Nat.min_le_left _ _)]
  have e2 : (j.set k r).drop (k + 1) = j.drop (k + 1) := List.drop_set_of_lt (by lia)
  simp only [e1, e2, List.getElem_set_self] at e
  simp only [e]

omit [Storage α] in
/-- The fold of a nonempty prefix of a list, from its first element. -/
theorem foldFirstList_take_succ (f : α → α → α) (init : α) (l : List α) (n : Nat)
    (hn : n < l.length) :
    foldFirstList f init (l.take (n + 1)) =
      Nat.fold n (fun u _ acc => f acc (l[u + 1]'(by lia))) (l[0]'(by lia)) := by
  induction n with
  | zero =>
    cases l with
    | nil => simp at hn
    | cons x xs => simp [foldFirstList]
  | succ n ih =>
    rw [Nat.fold_succ, ← ih (by lia)]
    cases l with
    | nil => simp at hn
    | cons x xs =>
      simp only [List.length_cons] at hn
      simp only [List.take_succ_cons, foldFirstList, List.getElem_cons_succ]
      rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by lia)]
      rfl

omit [Storage α] in
theorem foldFirstList_take_succ' (f : α → α → α) (init : α) (l : List α) {m n : Nat}
    (hmn : m = n + 1) (hn : n < l.length) :
    foldFirstList f init (l.take m) =
      Nat.fold n (fun u _ acc => f acc (l[u + 1]'(by lia))) (l[0]'(by lia)) := by
  subst hmn
  exact foldFirstList_take_succ f init l n hn

theorem getElem_toArray_withInitialRows (a : NDArray α) (init : α) (outer L inner : Nat)
    (h : a.shape.size = outer * L * inner) {o t i : Nat} (ho : o < outer) (ht : t < L + 1)
    (hi : i < inner) :
    (Storage.toArray (a.withInitialRows init outer L inner h))[(o * (L + 1) + t) * inner + i]'(by
        simp only [withInitialRows, Storage.toArray_ofFn2, Array.size_ofFn]
        rw [← Nat.mul_assoc]
        exact Nat.mul_add_mul_add_lt_mul_mul ho ht hi) =
      if h0 : t = 0 then init
      else a.toArray[(o * L + (t - 1)) * inner + i]'(by
        rw [size_toArray, h]; exact Nat.mul_add_mul_add_lt_mul_mul ho (by lia) hi) := by
  have hti : t * inner + i < (L + 1) * inner := Nat.mul_add_lt_mul_of_lt_of_lt' ht hi
  have e : (o * (L + 1) + t) * inner + i = (L + 1) * inner * o + (t * inner + i) := by
    rw [Nat.add_mul, Nat.mul_comm ((L + 1) * inner) o, Nat.mul_assoc]
    lia
  have hpos : 0 < (L + 1) * inner := by lia
  have h1 : ((o * (L + 1) + t) * inner + i) / ((L + 1) * inner) = o := by
    rw [e, Nat.mul_add_div hpos, Nat.div_eq_of_lt hti, Nat.add_zero]
  have h2 : ((o * (L + 1) + t) * inner + i) % ((L + 1) * inner) = t * inner + i := by
    rw [e, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hti
  simp only [withInitialRows, Storage.toArray_ofFn2, Array.getElem_ofFn, h1, h2]
  cases t with
  | zero => simp [hi]
  | succ s =>
    have hs : ¬ ((s + 1) * inner + i < inner) := by rw [Nat.succ_mul]; lia
    simp only [hs, ↓reduceDIte, Nat.add_one_ne_zero, Storage.get_eq', toArray]
    congr 1
    rw [Nat.add_sub_cancel, Nat.add_mul (o * L), Nat.succ_mul]
    generalize s * inner = x
    generalize o * L * inner = y
    lia

end NDArray

end Numeric
