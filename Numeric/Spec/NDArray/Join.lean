/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
import all Numeric.NDArray.Join
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.Spec.NDArray.Reduce
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Join`

The theorems about the definitions of `Numeric.NDArray.Join`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Join`.

## Main theorems

* `getElem_concat`: the entry of the concatenation at `j` is an entry of the array
  `(locate ns j[axis]).1` (`locate_spec`); `isSome_concat?_some`, `shape_of_concat?_eq_some` and
  `getElem_of_concat?_eq_some` state when `concat?` succeeds and what it gives;
  `getElem_concatFlat` gives the concatenation of the flattened arrays (`axis = none`).
* `getElem_stack`, `isSome_stack?`, `getElem_of_stack?_eq_some`: stacking along a new axis;
  `stack_unstack`: stacking the subarrays of `unstack` gives the array back.
* `getElem_select`, `getElem_unstack`, `getElem_getElem_unstack`, `isSome_unstack?`.
* `getElem_tile`, `isSome_tile?`, `tile?_eq_of_isSome`.
* `getElem_repeat`, `getElem_repeat_replicate` (a single repetition `r`: position `i` comes from
  `i / r`), `repeat?_eq`, `repeat?_single`, `repeat?_none_eq`, `repeat?_none_single`.
* `getElem_squeeze`, `squeeze?_eq`, `squeeze?_none` (`keptShape_map_beq_one`), `isSome_squeeze?`.
* `getElem_flip`, `flip_flip`, `flip?_eq`, `isSome_flip?`.
* `getElem_roll`, `getElem_rollFlat`, `roll?_none`, `roll?_eq_of_rollPairs`, `isSome_roll?`.
* `isSome_moveaxes?`, `moveaxes?_eq_permuteDims`, `getElem?_shape_of_moveaxes?_eq_some`,
  `getElem_of_moveaxes?_eq_some`: `moveaxes?` puts the axis `src[t]` at position `dst[t]`
  (`getElem?_moveaxesPerm`) and keeps the other axes in order (`filter_moveaxesPerm`).
* `concat!_eq`, `stack!_eq`, `unstack!_eq`, … : each `!` version is its `?` version where that
  succeeds.
-/

public section


universe u

namespace Numeric

open Shape

/-- Replacing a coordinate is removing it and inserting the new one. -/
theorem eraseIdx_insertIdx_eq_set {β : Type u} {j : List β} {axis : Nat} (h : axis < j.length) (x : β) :
    (j.eraseIdx axis).insertIdx axis x = j.set axis x := by
  apply List.ext_getElem
  · simp [List.length_insertIdx, List.length_eraseIdx_of_lt h]; lia
  · intro k h1 h2
    simp only [List.getElem_insertIdx, List.getElem_eraseIdx, List.getElem_set]
    split
    · split
      · lia
      · rfl
    · split
      · rename_i h3 h4; simp only [h4, ↓reduceIte]
      · split
        · lia
        · split
          · lia
          · congr 1; lia

/-- Position `i` of the concatenation is position `(locate ns i).2` of piece `(locate ns i).1`. -/
theorem locate_spec : {ns : List Nat} → {i : Nat} → i < ns.sum →
    (ns.take (locate ns i).1).sum + (locate ns i).2 = i
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    by_cases hi : i < n
    · simp [locate, hi]
    · simp only [locate, hi, ↓reduceIte, List.take_succ_cons, List.sum_cons]
      have := locate_spec (ns := ns) (i := i - n) (by simp at h; lia)
      lia

/-- A shape with an axis of length `0` has no entry. -/
theorem size_eq_zero_of_mem : ∀ {s : Shape}, 0 ∈ s → Shape.size s = 0
  | n :: s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · simp [size_eq_zero_of_mem h]

/-- Position `i` of the concatenation of `n` pieces of length `r` is position `i % r` of the piece
`i / r`. -/
theorem locate_replicate : ∀ {n r i : Nat}, i < n * r → locate (List.replicate n r) i = (i / r, i % r)
  | 0, r, i, h => by simp at h
  | n + 1, r, i, h => by
    have hr : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp at h
      · exact h0
    simp only [List.replicate_succ, locate]
    split
    · rename_i hi
      simp [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · rename_i hi
      rw [locate_replicate (n := n) (by rw [Nat.succ_mul] at h; lia)]
      have e1 : (i - r) / r + 1 = i / r := by
        rw [← Nat.add_div_right _ hr, Nat.sub_add_cancel (by lia)]
      have e2 : (i - r) % r = i % r := by
        conv => rhs; rw [show i = (i - r) + r by lia]
        rw [Nat.add_mod_right]
      rw [e1, e2]

/-- The row-major position of `j.set k x` in `s.set k n`, from the parts of `j` before and after
`k`. -/
theorem flatIndex_set_set {s : Shape} {k : Nat} (hk : k < s.length) {j : List Nat}
    (hj : j.length = s.length) (n x : Nat) :
    flatIndex (s.set k n) (j.set k x) = flatIndex (s.take k) (j.take k) * (n * size (s.drop (k + 1))) +
      x * size (s.drop (k + 1)) + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  rw [List.set_eq_take_append_cons_drop, List.set_eq_take_append_cons_drop]
  simp only [hk, show k < j.length by lia, ↓reduceIte]
  rw [flatIndex_append (by simp; lia), flatIndex_cons_cons, size_cons, Nat.add_assoc]

theorem flatIndex_eq_set {s : Shape} {k : Nat} (hk : k < s.length) {j : List Nat}
    (hj : j.length = s.length) :
    flatIndex s j = flatIndex (s.take k) (j.take k) * (s[k] * size (s.drop (k + 1))) +
      j[k]'(by lia) * size (s.drop (k + 1)) + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  have := flatIndex_set_set hk hj s[k] (j[k]'(by lia))
  rwa [List.set_getElem_self, List.set_getElem_self] at this

theorem InBounds.take_drop_of_set {s : Shape} {k n : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j (s.set k n)) :
    InBounds (j.take k) (s.take k) ∧ InBounds (j.drop (k + 1)) (s.drop (k + 1)) := by
  rw [List.set_eq_take_append_cons_drop] at hj
  simp only [hk, ↓reduceIte] at hj
  have hj' : InBounds j (s.take k ++ ([n] ++ s.drop (k + 1))) := hj
  have hl : (s.take k).length = k := by simp; lia
  obtain ⟨h1, -, h3, -⟩ := hj'.parts
  rw [hl] at h1 h3
  exact ⟨h1, by simpa using h3⟩

theorem flatIndex_take_one_drop {j : List Nat} {k n : Nat} (h : k < j.length) :
    flatIndex [n] ((j.drop k).take 1) = j[k] := by
  rw [List.drop_eq_getElem_cons h]
  simp only [List.take_succ_cons, List.take_zero, flatIndex_cons_cons, size_nil, Nat.mul_one,
    flatIndex_nil_left, Nat.add_zero]

theorem getD_eq_getElem' {j : List Nat} {k : Nat} (h : k < j.length) : j.getD k 0 = j[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- `getOrPanic` of a value is that value: the `!` versions agree with the `?` versions where these
succeed. -/
@[simp] theorem getOrPanic_some {β : Type u} [Inhabited β] (b : β) (msg : String) :
    getOrPanic (some b) msg = b := by
  rfl

namespace NDArray

variable {α : Type u} [Storage α]

theorem rowEntry_congr {P p : Nat} (hp : p < P) (srcs : List (Storage.RowSrc α P)) {r r' : Nat}
    (hr : r < (srcs.map (·.len)).sum) (hr' : r' < (srcs.map (·.len)).sum) (e : r = r') :
    Storage.rowEntry p hp srcs r hr = Storage.rowEntry p hp srcs r' hr' := by
  subst e; rfl

theorem concat_entry_lt {P p S x B b n : Nat} (hp : p < P) (hn : P * (n * B) ≤ S) (hx : x < n)
    (hb : b < B) : p * (n * B) + (x * B + b) < S := by
  have h1 := gatherAxis_off_bound (B := B) hx
  have h2 := slab_bound (o := x * B + b) (len := 1) hn hp (by lia)
  lia

theorem rowEntry_rowSrcs_concat {P B axis p : Nat} (hp : p < P) {b : Nat} (hb : b < B) :
    ∀ (as : List (NDArray α)) (hle : ∀ a ∈ as, P * (a.shape.getD axis 0 * B) ≤ a.shape.size)
      (i c x : Nat) (_ : locate (concatLengths (shapes as) axis) i = (c, x)) (hc : c < as.length)
      (hx : x < (as[c]'hc).shape.getD axis 0)
      (hr : i * B + b < ((rowSrcs P (fun a => a.shape.getD axis 0 * B) as hle).map (·.len)).sum),
      Storage.rowEntry p hp (rowSrcs P (fun a => a.shape.getD axis 0 * B) as hle) (i * B + b) hr =
        (as[c]'hc).toArray[p * ((as[c]'hc).shape.getD axis 0 * B) + (x * B + b)]'(by
          rw [size_toArray]
          exact concat_entry_lt hp (hle _ (List.getElem_mem hc)) hx hb)
  | [], _, _, _, _, _, hc, _, _ => by simp at hc
  | a :: as, hle, i, c, x, hloc, hc, hx, hr => by
    have hloc' : locate (a.shape.getD axis 0 :: concatLengths (shapes as) axis) i = (c, x) := hloc
    by_cases hi : i < a.shape.getD axis 0
    · simp only [locate, hi, ↓reduceIte, Prod.mk.injEq] at hloc'
      obtain ⟨rfl, rfl⟩ := hloc'
      have hlt : i * B + b < a.shape.getD axis 0 * B := by
        have := gatherAxis_off_bound (B := B) hi
        lia
      simp only [rowSrcs, Storage.rowEntry, hlt, ↓reduceDIte]
      rfl
    · simp only [locate, hi, ↓reduceIte, Prod.mk.injEq] at hloc'
      obtain ⟨hc', hx'⟩ := hloc'
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by lia⟩
      have hlt : ¬ i * B + b < a.shape.getD axis 0 * B := by
        have := Nat.mul_le_mul_right B (Nat.le_of_not_lt hi)
        lia
      have e : i * B + b - a.shape.getD axis 0 * B = (i - a.shape.getD axis 0) * B + b := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right B (Nat.le_of_not_lt hi)
        lia
      simp only [rowSrcs, Storage.rowEntry, hlt, ↓reduceDIte]
      have hr' : (i - a.shape.getD axis 0) * B + b <
          ((rowSrcs P (fun a => a.shape.getD axis 0 * B) as
            fun b hb => hle b (List.mem_cons_of_mem _ hb)).map (·.len)).sum := by
        simp only [rowSrcs, List.map_cons, List.sum_cons] at hr
        lia
      rw [rowEntry_congr hp _ _ hr' e]
      exact rowEntry_rowSrcs_concat hp hb as _ (i - a.shape.getD axis 0) c' x
        (by rw [← hx']; exact Prod.ext (Nat.succ.inj hc') rfl) (by simpa using hc) hx hr'

theorem rowEntry_rowSrcs_stack {P B p : Nat} (hp : p < P) {b : Nat} (hb : b < B) :
    ∀ (as : List (NDArray α)) (hle : ∀ a ∈ as, P * B ≤ a.shape.size) (c : Nat) (hc : c < as.length)
      (hr : c * B + b < ((rowSrcs P (fun _ => B) as hle).map (·.len)).sum),
      Storage.rowEntry p hp (rowSrcs P (fun _ => B) as hle) (c * B + b) hr =
        (as[c]'hc).toArray[p * B + b]'(by
          rw [size_toArray]
          have := slab_bound (o := b) (len := 1) (hle _ (List.getElem_mem hc)) hp (by lia)
          lia)
  | [], _, _, hc, _ => by simp at hc
  | a :: as, hle, 0, hc, hr => by
    simp only [rowSrcs, Storage.rowEntry, Nat.zero_mul, Nat.zero_add, hb, ↓reduceDIte]
    rfl
  | a :: as, hle, c + 1, hc, hr => by
    have hlt : ¬ (c + 1) * B + b < B := by rw [Nat.succ_mul]; lia
    simp only [rowSrcs, Storage.rowEntry, hlt, ↓reduceDIte]
    have hr' : c * B + b < ((rowSrcs P (fun _ => B) as
        fun b hb => hle b (List.mem_cons_of_mem _ hb)).map (·.len)).sum := by
      simp only [rowSrcs, List.map_cons, List.sum_cons] at hr
      rw [Nat.succ_mul] at hr
      lia
    rw [rowEntry_congr hp _ _ hr' (by rw [Nat.succ_mul]; lia)]
    exact rowEntry_rowSrcs_stack hp hb as _ c (by simpa using hc) hr'

@[simp] theorem shape_concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    (concat as axis h).shape = concatShape (shapes as) axis := by rfl

@[simp] theorem getElem_concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis)
    (j : List Nat) (hj : InBounds j (concat as axis h).shape) :
    (concat as axis h)[j] =
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h (by simpa using hj)))[
        j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h (by simpa using hj)) := by
  have hj' : InBounds j (concatShape (shapes as) axis) := hj
  have hax := h.axis_lt
  have hjl : j.length = ((shapes as).headD []).length := by
    rw [hj'.length_eq]; simp [concatShape]
  have hjax : j.getD axis 0 < (concatLengths (shapes as) axis).sum := h.getD_lt hj'
  have hc := concat_locate_lt h hj'
  have hx := locate_snd_lt hjax
  obtain ⟨hp, hb⟩ := hj'.take_drop_of_set hax
  have hL : ((rowSrcs _ (fun a => a.shape.getD axis 0 *
      Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum =
      (concatLengths (shapes as) axis).sum * Shape.size (((shapes as).headD []).drop (axis + 1)) := by
    rw [map_len_rowSrcs, sum_map_mul_right]
    simp only [concatLengths, List.map_map]
    rfl
  have hout : flatIndex (concat as axis h).shape j =
      flatIndex (((shapes as).headD []).take axis) (j.take axis) *
        ((rowSrcs _ (fun a => a.shape.getD axis 0 *
          Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum +
        (j.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)) +
          flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1))) := by
    rw [hL, shape_concat, concatShape]
    conv => lhs; rw [← List.set_getElem_self (as := j) (by lia : axis < j.length)]
    rw [flatIndex_set_set hax hjl, getD_eq_getElem' (by lia), Nat.add_assoc]
  have hmem : (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'hc).shape ∈ shapes as :=
    List.mem_map_of_mem (List.getElem_mem hc)
  have hsrc : flatIndex (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'hc).shape
      (j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2) =
      flatIndex (((shapes as).headD []).take axis) (j.take axis) *
        ((as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'hc).shape.getD axis 0 *
          Shape.size (((shapes as).headD []).drop (axis + 1))) +
        ((locate (concatLengths (shapes as) axis) (j.getD axis 0)).2 *
          Shape.size (((shapes as).headD []).drop (axis + 1)) +
          flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1))) := by
    conv => lhs; rw [h.eq_set hmem]
    rw [flatIndex_set_set hax hjl, Nat.add_assoc]
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [hout, hsrc]
  have hr : j.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)) +
      flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1)) <
      ((rowSrcs _ (fun a => a.shape.getD axis 0 *
        Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum := by
    rw [hL]
    have := gatherAxis_off_bound (B := Shape.size (((shapes as).headD []).drop (axis + 1))) hjax
    have := flatIndex_lt hb
    lia
  exact (Storage.getElem_toArray_concatRows _ _ (flatIndex_lt hp) hr _).trans
    (rowEntry_rowSrcs_concat (flatIndex_lt hp) (flatIndex_lt hb) as _ _ _ _ rfl hc
      (by have := hx; simpa [concatLengths, List.getD_eq_getElem?_getD] using this) hr)

/-- `concat?` with an axis succeeds exactly when the axis is valid for the first array and the shapes
are compatible along it. -/
theorem concat?_some_eq {as : List (NDArray α)} {ax : Int} {k : Nat}
    (hk : normalizeAxis ((as.headD default).ndim) ax = some k) (h : ConcatCompat (shapes as) k) :
    concat? as (some ax) = some (concat as k h) := by
  cases as with
  | nil => exact h.elim
  | cons a rest =>
    simp only [List.headD_cons] at hk
    simp only [concat?, hk, h, ↓reduceDIte]

theorem concat?_none_eq {as : List (NDArray α)} (h : as ≠ []) :
    concat? as none = some (concatFlat as h) := by
  cases as with
  | nil => exact absurd rfl h
  | cons a rest => rfl

/-- On a list whose first array has the axis `ax`, normalized to `k`, `concat?` concatenates along
`k` when the shapes agree outside `k`, and fails otherwise. -/
theorem concat?_cons_some {a : NDArray α} {rest : List (NDArray α)} {ax : Int} {k : Nat}
    (hk : normalizeAxis a.ndim ax = some k) :
    concat? (a :: rest) (some ax) =
      if h : ConcatCompat (shapes (a :: rest)) k then some (concat _ k h) else none := by
  simp only [concat?, hk]

/-- `concat?` along an axis succeeds exactly when the axis is an axis of the first array and the
shapes agree outside it (`ConcatCompat`, which also asks for at least one array). -/
theorem isSome_concat?_some (as : List (NDArray α)) (ax : Int) :
    (concat? as (some ax)).isSome ↔
      ∃ k, normalizeAxis (as.headD default).ndim ax = some k ∧ ConcatCompat (shapes as) k := by
  cases as with
  | nil => simp [concat?, ConcatCompat]
  | cons a rest =>
    simp only [List.headD_cons]
    cases hk : normalizeAxis a.ndim ax with
    | none => simp [concat?, hk]
    | some k =>
      rw [concat?_cons_some hk]
      split
      · rename_i h
        simp only [Option.isSome_some, true_iff]
        exact ⟨k, rfl, h⟩
      · rename_i h
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro k' hk'
        cases hk'
        exact h

/-- `concat?` without an axis succeeds exactly on a nonempty list. -/
theorem isSome_concat?_none (as : List (NDArray α)) : (concat? as none).isSome ↔ as ≠ [] := by
  cases as with
  | nil => simp [concat?]
  | cons a rest => simp [concat?]

/-- The shapes of a successful `concat?` along the axis `ax`, normalized to `k`, are compatible. -/
theorem concatCompat_of_concat?_eq_some {as : List (NDArray α)} {ax : Int} {k : Nat}
    {b : NDArray α} (h : concat? as (some ax) = some b)
    (hk : normalizeAxis (as.headD default).ndim ax = some k) : ConcatCompat (shapes as) k := by
  obtain ⟨k', hk', hc⟩ := (isSome_concat?_some as ax).1 (by rw [h]; rfl)
  rw [hk] at hk'
  cases hk'
  exact hc

/-- A successful `concat?` along the axis `ax`, normalized to `k`, is `concat` along `k`. -/
theorem eq_concat_of_concat?_eq_some {as : List (NDArray α)} {ax : Int} {k : Nat}
    {b : NDArray α} (h : concat? as (some ax) = some b)
    (hk : normalizeAxis (as.headD default).ndim ax = some k) :
    b = concat as k (concatCompat_of_concat?_eq_some h hk) := by
  rw [concat?_some_eq hk (concatCompat_of_concat?_eq_some h hk), Option.some.injEq] at h
  exact h.symm

/-- The shape of a successful `concat?` along the axis `ax`, normalized to `k`: the shape of the
arrays, with the sum of their lengths along `k`. -/
theorem shape_of_concat?_eq_some {as : List (NDArray α)} {ax : Int} {k : Nat} {b : NDArray α}
    (h : concat? as (some ax) = some b) (hk : normalizeAxis (as.headD default).ndim ax = some k) :
    b.shape = concatShape (shapes as) k := by
  rw [eq_concat_of_concat?_eq_some h hk, shape_concat]

/-- The entry at `j` of a successful `concat?` along the axis `ax`, normalized to `k`: the position
`j[k]` along `k` is the position `x` of the array number `c` of `as`, where
`(c, x) = locate ns j[k]` for the lengths `ns` of the arrays along `k`. -/
theorem getElem_of_concat?_eq_some {as : List (NDArray α)} {ax : Int} {k : Nat} {b : NDArray α}
    (h : concat? as (some ax) = some b) (hk : normalizeAxis (as.headD default).ndim ax = some k)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = (as[(locate (concatLengths (shapes as) k) (j.getD k 0)).1]'(concat_locate_lt
        (concatCompat_of_concat?_eq_some h hk) (shape_of_concat?_eq_some h hk ▸ hj)))[
      j.set k (locate (concatLengths (shapes as) k) (j.getD k 0)).2]'(concat_inBounds
        (concatCompat_of_concat?_eq_some h hk) (shape_of_concat?_eq_some h hk ▸ hj)) := by
  rw [getElem_of_eq (eq_concat_of_concat?_eq_some h hk), getElem_concat]

/-- `concat!` is `concat?` where it succeeds. -/
theorem concat!_eq {as : List (NDArray α)} {axis : Option Int} {b : NDArray α}
    (h : concat? as axis = some b) : concat! as axis = b := by
  simp [concat!, h]

/-! ### Concatenation of the flattened arrays -/

/-- The concatenation of the flattened arrays has one axis, of length the total number of entries. -/
@[simp] theorem shape_concatFlat (as : List (NDArray α)) (h : as ≠ []) :
    (concatFlat as h).shape = [(as.map (·.shape.size)).sum] := by
  cases as with
  | nil => exact absurd rfl h
  | cons a rest =>
    simp only [concatFlat, shape_concat, concatShape, concatLengths, List.map_map]
    simp [flatten, Function.comp_def]

/-- The position of a valid multi-index of `concatFlat` is below the total number of entries. -/
theorem headD_lt_sum_of_inBounds {as : List (NDArray α)} (h : as ≠ []) {j : List Nat}
    (hj : InBounds j (concatFlat as h).shape) : j.headD 0 < (as.map (·.shape.size)).sum := by
  rw [shape_concatFlat] at hj
  match j, hj with
  | [i], hj => exact hj.1

/-- The array of the entry at `j` of `concatFlat` is one of the arrays. -/
theorem concatFlat_locate_lt {as : List (NDArray α)} (h : as ≠ []) {j : List Nat}
    (hj : InBounds j (concatFlat as h).shape) :
    (locate (as.map (·.shape.size)) (j.headD 0)).1 < as.length := by
  have := locate_fst_lt (headD_lt_sum_of_inBounds h hj)
  simpa using this

/-- The position of the entry at `j` of `concatFlat` in its array is a position of that array. -/
theorem concatFlat_locate_snd_lt {as : List (NDArray α)} (h : as ≠ []) {j : List Nat}
    (hj : InBounds j (concatFlat as h).shape) :
    (locate (as.map (·.shape.size)) (j.headD 0)).2 <
      (as[(locate (as.map (·.shape.size)) (j.headD 0)).1]'(concatFlat_locate_lt h hj)).toArray.size := by
  have := locate_snd_lt (headD_lt_sum_of_inBounds h hj)
  simpa using this

/-- The lengths of the flattened arrays are their numbers of entries. -/
theorem concatLengths_shapes_flatten (as : List (NDArray α)) :
    concatLengths (shapes (as.map flatten)) 0 = as.map (·.shape.size) := by
  simp [concatLengths, flatten, shape_reshape, Function.comp_def]

/-- The entry of `concatFlat` at position `i` is the entry at the row-major position `x` of the
array number `c`, where `(c, x) = locate ns i` for the numbers of entries `ns` of the arrays. -/
theorem getElem_concatFlat (as : List (NDArray α)) (h : as ≠ []) (j : List Nat)
    (hj : InBounds j (concatFlat as h).shape) :
    (concatFlat as h)[j] = (as[(locate (as.map (·.shape.size)) (j.headD 0)).1]'(
      concatFlat_locate_lt h hj)).toArray[(locate (as.map (·.shape.size)) (j.headD 0)).2]'(
      concatFlat_locate_snd_lt h hj) := by
  have hj' := hj
  rw [shape_concatFlat] at hj'
  obtain ⟨i, rfl⟩ : ∃ i, j = [i] := by
    match j, hj' with
    | [i], _ => exact ⟨i, rfl⟩
  rw [getElem_of_eq (show concatFlat as h = concat (as.map flatten) 0 (concatCompat_flatten h) from rfl),
    getElem_concat]
  simp only [List.getElem_map, getElem_toArray, concatLengths_shapes_flatten, List.getD_cons_zero,
    List.headD_cons, List.set_cons_zero, getElem_flatten]

@[simp] theorem shape_stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) :
    (stack as s hs axis hax).shape = s.insertIdx axis as.length := by rfl

@[simp] theorem getElem_stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) (j : List Nat) (hj : InBounds j (stack as s hs axis hax).shape) :
    (stack as s hs axis hax)[j] =
      (as[j.getD axis 0]'(stack_getD_lt hax (show InBounds j (s.insertIdx axis as.length) by simpa using hj)))[j.eraseIdx axis]'(by
        rw [hs _ (List.getElem_mem _)]
        exact stack_inBounds (show InBounds j (s.insertIdx axis as.length) by simpa using hj)) := by
  have hj' : InBounds j (s.insertIdx axis as.length) := hj
  have hjl : j.length = s.length + 1 := by
    rw [hj'.length_eq, List.length_insertIdx_of_le_length hax]
  have hc : j.getD axis 0 < as.length := stack_getD_lt hax hj'
  rw [insertIdx_eq_take_cons_drop hax] at hj'
  have hsplit : j = j.take axis ++ j.getD axis 0 :: j.drop (axis + 1) := by
    rw [getD_eq_getElem' (by lia), take_append_getElem_cons_drop]
  have hj'' := hj'
  rw [hsplit] at hj''
  have hlen : (j.take axis).length = (s.take axis).length := by simp; lia
  have hp := hj''.append_left hlen
  have hb := (hj''.append_right hlen).2
  have hout : flatIndex (stack as s hs axis hax).shape j =
      flatIndex (s.take axis) (j.take axis) *
        ((rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis)).map (·.len)).sum +
        (j.getD axis 0 * Shape.size (s.drop axis) + flatIndex (s.drop axis) (j.drop (axis + 1))) := by
    rw [map_len_rowSrcs, sum_map_const, shape_stack, insertIdx_eq_take_cons_drop hax]
    conv => lhs; rw [hsplit]
    rw [flatIndex_append hlen, flatIndex_cons_cons, size_cons]
  have hsrc : flatIndex (as[j.getD axis 0]'hc).shape (j.eraseIdx axis) =
      flatIndex (s.take axis) (j.take axis) * Shape.size (s.drop axis) +
        flatIndex (s.drop axis) (j.drop (axis + 1)) := by
    rw [hs _ (List.getElem_mem hc), List.eraseIdx_eq_take_drop_succ]
    conv => lhs; rw [← List.take_append_drop axis s]
    rw [flatIndex_append hlen]
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [hout, hsrc]
  have hr : j.getD axis 0 * Shape.size (s.drop axis) + flatIndex (s.drop axis) (j.drop (axis + 1)) <
      ((rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis)).map (·.len)).sum := by
    rw [map_len_rowSrcs, sum_map_const]
    have := gatherAxis_off_bound (B := Shape.size (s.drop axis)) hc
    have := flatIndex_lt hb
    lia
  exact (Storage.getElem_toArray_concatRows _ _ (flatIndex_lt hp) hr _).trans
    (rowEntry_rowSrcs_stack (flatIndex_lt hp) (flatIndex_lt hb) as _ _ hc hr)

/-- `stack?` succeeds on arrays of the same shape with a valid axis. -/
theorem stack?_eq {a : NDArray α} {rest : List (NDArray α)} {axis : Int} {k : Nat}
    (hs : ∀ b ∈ a :: rest, b.shape = a.shape) (hk : normalizeAxis (a.ndim + 1) axis = some k) :
    stack? (a :: rest) axis = some (stack (a :: rest) a.shape hs k (stack_axis_le hk)) := by
  simp only [stack?]
  split
  · split
    · rename_i h; rw [hk] at h; cases h
    · rename_i k' h; rw [hk] at h; cases h; rfl
  · contradiction

/-- `stack?` succeeds exactly on a nonempty list of arrays of the same shape, with an axis of the
result (in `-(ndim + 1), …, ndim`). -/
theorem isSome_stack? (as : List (NDArray α)) (axis : Int) :
    (stack? as axis).isSome ↔ as ≠ [] ∧ (∀ b ∈ as, b.shape = (as.headD default).shape) ∧
      (normalizeAxis ((as.headD default).ndim + 1) axis).isSome := by
  cases as with
  | nil => simp [stack?]
  | cons a rest =>
    simp only [List.headD_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    by_cases hs : ∀ b ∈ a :: rest, b.shape = a.shape
    · cases hk : normalizeAxis (a.ndim + 1) axis with
      | none =>
        have : stack? (a :: rest) axis = none := by
          simp only [stack?]
          split
          · split
            · rfl
            · rename_i h; rw [hk] at h; cases h
          · rename_i h; exact absurd hs h
        rw [this]
        exact ⟨fun h => absurd h (by simp), fun h => absurd h.2 (by simp)⟩
      | some k =>
        rw [stack?_eq hs hk]
        exact ⟨fun _ => ⟨hs, rfl⟩, fun _ => rfl⟩
    · have : stack? (a :: rest) axis = none := by simp only [stack?, hs, ↓reduceDIte]
      rw [this]
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 hs⟩

/-- A successful `stack?`, with the axis `axis` normalized to `k`, is `stack` along `k`. -/
theorem eq_stack_of_stack?_eq_some {as : List (NDArray α)} {axis : Int} {k : Nat} {b : NDArray α}
    (h : stack? as axis = some b) (hk : normalizeAxis ((as.headD default).ndim + 1) axis = some k) :
    ∃ (hs : ∀ c ∈ as, c.shape = (as.headD default).shape) (hax : k ≤ (as.headD default).shape.length),
      b = stack as (as.headD default).shape hs k hax := by
  cases as with
  | nil => simp [stack?] at h
  | cons a rest =>
    simp only [List.headD_cons] at hk ⊢
    have hs : ∀ c ∈ a :: rest, c.shape = a.shape := by
      have := ((isSome_stack? (a :: rest) axis).1 (by rw [h]; rfl)).2.1
      simpa using this
    rw [stack?_eq hs hk, Option.some.injEq] at h
    exact ⟨hs, stack_axis_le hk, h.symm⟩

/-- The shape of a successful `stack?`, with the axis `axis` normalized to `k`: the common shape of
the arrays, with an axis of length the number of arrays inserted at position `k`. -/
theorem shape_of_stack?_eq_some {as : List (NDArray α)} {axis : Int} {k : Nat} {b : NDArray α}
    (h : stack? as axis = some b) (hk : normalizeAxis ((as.headD default).ndim + 1) axis = some k) :
    b.shape = (as.headD default).shape.insertIdx k as.length := by
  obtain ⟨hs, hax, rfl⟩ := eq_stack_of_stack?_eq_some h hk
  rfl

/-- The array of the entry at `j` of a successful `stack?` is one of the arrays. -/
theorem stack?_getD_lt {as : List (NDArray α)} {axis : Int} {k : Nat} {b : NDArray α}
    (h : stack? as axis = some b) (hk : normalizeAxis ((as.headD default).ndim + 1) axis = some k)
    {j : List Nat} (hj : InBounds j b.shape) : j.getD k 0 < as.length := by
  obtain ⟨hs, hax, rfl⟩ := eq_stack_of_stack?_eq_some h hk
  exact stack_getD_lt hax hj

/-- The multi-index of the entry at `j` of a successful `stack?` is valid in its array. -/
theorem stack?_inBounds {as : List (NDArray α)} {axis : Int} {k : Nat} {b : NDArray α}
    (h : stack? as axis = some b) (hk : normalizeAxis ((as.headD default).ndim + 1) axis = some k)
    {j : List Nat} (hj : InBounds j b.shape) :
    InBounds (j.eraseIdx k) (as[j.getD k 0]'(stack?_getD_lt h hk hj)).shape := by
  obtain ⟨hs, hax, rfl⟩ := eq_stack_of_stack?_eq_some h hk
  rw [hs _ (List.getElem_mem _)]
  exact stack_inBounds hj

/-- The entry at `j` of a successful `stack?`, with the axis `axis` normalized to `k`: the entry of
the array number `j[k]` at `j` without its coordinate `k`. -/
theorem getElem_of_stack?_eq_some {as : List (NDArray α)} {axis : Int} {k : Nat} {b : NDArray α}
    (h : stack? as axis = some b) (hk : normalizeAxis ((as.headD default).ndim + 1) axis = some k)
    (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = (as[j.getD k 0]'(stack?_getD_lt h hk hj))[j.eraseIdx k]'(stack?_inBounds h hk hj) := by
  obtain ⟨hs, hax, e⟩ := eq_stack_of_stack?_eq_some h hk
  rw [getElem_of_eq e, getElem_stack]

/-- `stack!` is `stack?` where it succeeds. -/
theorem stack!_eq {as : List (NDArray α)} {axis : Int} {b : NDArray α} (h : stack? as axis = some b) :
    stack! as axis = b := by
  simp [stack!, h]

@[simp] theorem shape_select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) :
    (a.select axis k hk).shape = a.shape.eraseIdx axis := by
  unfold select
  exact shape_gatherCert ..

@[simp] theorem getElem_select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0)
    (j : List Nat) (hj : InBounds j (a.select axis k hk).shape) :
    (a.select axis k hk)[j] = a[j.insertIdx axis k]'(select_inBounds hk (by simpa using hj)) :=
  getElem_gatherCert ..

@[simp] theorem length_unstack (a : NDArray α) (axis : Nat) :
    (a.unstack axis).length = a.shape.getD axis 0 := by
  simp [unstack]

@[simp] theorem getElem_unstack (a : NDArray α) (axis k : Nat) (hk : k < (a.unstack axis).length) :
    (a.unstack axis)[k] = a.select axis k (by simpa using hk) := by
  simp [unstack]

theorem unstack?_eq {a : NDArray α} {axis : Int} {k : Nat} (hk : normalizeAxis a.ndim axis = some k) :
    a.unstack? axis = some (a.unstack k) := by
  simp [unstack?, hk]

/-- The array `k` of `unstack a axis` has at `j` the entry of `a` at `j` with `k` inserted at
position `axis`. -/
theorem getElem_getElem_unstack (a : NDArray α) (axis k : Nat) (hk : k < (a.unstack axis).length)
    (j : List Nat) (hj : InBounds j ((a.unstack axis)[k]).shape) :
    (a.unstack axis)[k][j] = a[j.insertIdx axis k]'(select_inBounds (by simpa using hk)
      (by simpa using hj)) := by
  rw [getElem_of_eq (getElem_unstack a axis k hk), getElem_select]

/-- `unstack?` succeeds exactly on an axis of `a`. -/
theorem isSome_unstack? (a : NDArray α) (axis : Int) :
    (a.unstack? axis).isSome ↔ (normalizeAxis a.ndim axis).isSome := by
  simp [unstack?]

/-- `unstack!` is `unstack?` where it succeeds. -/
theorem unstack!_eq {a : NDArray α} {axis : Int} {bs : List (NDArray α)}
    (h : a.unstack? axis = some bs) : a.unstack! axis = bs := by
  simp [unstack!, h]

theorem shape_of_mem_unstack {a : NDArray α} {axis : Nat} :
    ∀ b ∈ a.unstack axis, b.shape = a.shape.eraseIdx axis := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
  simp

/-- Stacking the subarrays of `a` along `axis` gives `a` back. -/
theorem stack_unstack (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) :
    stack (a.unstack axis) (a.shape.eraseIdx axis) shape_of_mem_unstack axis
      (by have : axis < a.shape.length := hax; rw [List.length_eraseIdx_of_lt this]; lia) = a := by
  have hax' : axis < a.shape.length := hax
  have hs : (a.shape.eraseIdx axis).insertIdx axis (a.unstack axis).length = a.shape := by
    rw [length_unstack, eraseIdx_insertIdx_eq_set hax', List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hax', Option.getD_some, List.set_getElem_self]
  refine NDArray.ext hs fun j h1 h2 => ?_
  have hlen : axis < j.length := by rw [h2.length_eq]; exact hax'
  rw [getElem_stack]
  simp only [getElem_unstack, getElem_select]
  exact getElem_congr (by rw [eraseIdx_insertIdx_eq_set hlen, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some, List.set_getElem_self]) _

end NDArray

/-- The multi-index of the view of `tile` at the multi-index `j` of the result: each coordinate
`x` along an axis of length `n * r` is split into `x / n` and `x % n`. -/
def tileSplit : Shape → List Nat → List Nat
  | n :: ns, x :: js => x / n :: x % n :: tileSplit ns js
  | _, _ => []

theorem tileSplit_spec : {ns rs : Shape} → {j : List Nat} → ns.length = rs.length →
    InBounds j (List.zipWith (· * ·) ns rs) →
    InBounds (tileSplit ns j) (tileView rs ns) ∧
      flatIndex (tileView rs ns) (tileSplit ns j) = flatIndex (List.zipWith (· * ·) ns rs) j
  | n :: ns, r :: rs, x :: js, hl, hj => by
    have hx : x < n * r := hj.1
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    obtain ⟨ih1, ih2⟩ := tileSplit_spec (ns := ns) (rs := rs) (by simpa using hl) hj.2
    refine ⟨⟨(Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_comm]; exact hx), Nat.mod_lt _ hn, ih1⟩, ?_⟩
    have hsz := size_tileView rs ns (by simp at hl; lia)
    simp only [tileSplit, tileView, List.zipWith_cons_cons, flatIndex_cons_cons, size_cons, ih2, hsz]
    rw [← Nat.mul_assoc, Nat.mul_comm (x / n) n, ← Nat.add_assoc, ← Nat.add_mul, Nat.div_add_mod]
  | [], [], [], _, _ => ⟨trivial, rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => hj.elim
  | [], [], _ :: _, _, hj => hj.elim

theorem tileViewSource_tileSplit : (ns : Shape) → (j : List Nat) → j.length = ns.length →
    tileViewSource (tileSplit ns j) = List.zipWith (· % ·) j ns
  | n :: ns, x :: js, h => by
    simp [tileSplit, tileViewSource, tileViewSource_tileSplit ns js (by simpa using h)]
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem zipWith_mod_replicate_one : (j : List Nat) →
    List.zipWith (· % ·) j (List.replicate j.length 1) = List.replicate j.length 0
  | [] => rfl
  | x :: j => by simp [List.replicate_succ, zipWith_mod_replicate_one j, Nat.mod_one]

theorem flatIndex_replicate_zero (k : Nat) :
    flatIndex (List.replicate k 1) (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem flatIndex_tileSource {s : Shape} {reps : List Nat} {j : List Nat}
    (hj : j.length = max reps.length s.length) :
    flatIndex (padLeft s reps.length) (List.zipWith (· % ·) j (padLeft s reps.length)) =
      flatIndex s (tileSource s reps j) := by
  unfold tileSource padLeft
  generalize hk : reps.length - s.length = k
  have hjk : (j.take k).length = k := by simp; lia
  have e : List.zipWith (· % ·) j (List.replicate k 1 ++ s) =
      List.replicate k 0 ++ List.zipWith (· % ·) (j.drop k) s := by
    conv => lhs; rw [← List.take_append_drop k j]
    rw [List.zipWith_append (by simp; lia)]
    have e1 : List.replicate k 1 = List.replicate (j.take k).length 1 := by rw [hjk]
    rw [e1, zipWith_mod_replicate_one, hjk]
  rw [e, List.drop_left' (by simp), flatIndex_append (by simp), flatIndex_replicate_zero]
  simp

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_tile (a : NDArray α) (reps : List Nat) :
    (a.tile reps).shape = tileShape a.shape reps := by rfl

@[simp] theorem getElem_tile (a : NDArray α) (reps : List Nat) (j : List Nat)
    (hj : InBounds j (a.tile reps).shape) :
    (a.tile reps)[j] = a[tileSource a.shape reps j]'(inBounds_tileSource (by simpa using hj)) := by
  have hj' : InBounds j (tileShape a.shape reps) := hj
  have hl : (padLeft a.shape reps.length).length = (padLeft reps a.shape.length).length := by
    simp; lia
  obtain ⟨hin, hflat⟩ := tileSplit_spec hl hj'
  refine (getElem_reshape _ _ _ j _).trans ?_
  rw [getElem_gatherAffine, getElem_eq_toArray]
  congr 1
  rw [shape_gatherAffine, show tileShape a.shape reps = List.zipWith (· * ·)
    (padLeft a.shape reps.length) (padLeft reps a.shape.length) from rfl, ← hflat,
    unflattenIndex_flatIndex hin, dot_tileStrides hin,
    tileViewSource_tileSplit _ _ (by rw [hj'.length_eq]; simp [tileShape]; lia), ← flatIndex_eq_dot,
    flatIndex_tileSource (by rw [hj'.length_eq]; simp [tileShape]; lia)]
  lia

/-- `tile?` succeeds on nonnegative repetitions. -/
theorem tile?_eq {a : NDArray α} {reps : List Int} (h : ∀ r ∈ reps, 0 ≤ r) :
    a.tile? reps = some (a.tile (reps.map Int.toNat)) := by
  have hany : ((List.zip (padLeft a.shape reps.length)
      (List.replicate (a.shape.length - reps.length) false ++ reps.map fun k => decide (k < 0))).any
        fun (n, neg) => neg && (n != 0 || a.shape.size != 0)) = false := by
    rw [List.any_eq_false]
    rintro ⟨n, neg⟩ hp
    have hneg := (List.of_mem_zip hp).2
    simp only [List.mem_append, List.mem_replicate, List.mem_map] at hneg
    rcases hneg with ⟨-, rfl⟩ | ⟨r, hr, rfl⟩
    · simp
    · have := h r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro; lia
  simp only [tile?, hany, Bool.false_eq_true, ↓reduceIte]

/-- Whenever it succeeds, `tile?` is `tile` with the repetitions converted to natural numbers
(negative repetitions, accepted on axes of length `0`, become `0`). -/
theorem tile?_eq_of_isSome {a : NDArray α} {reps : List Int} (h : (a.tile? reps).isSome) :
    a.tile? reps = some (a.tile (reps.map Int.toNat)) := by
  unfold tile? at h ⊢
  dsimp only at h ⊢
  split
  · rename_i h'; simp [h'] at h
  · rfl

/-- `tile?` succeeds exactly when every negative repetition falls on an axis of length `0` of the
shape padded on the left with `1`s. -/
theorem isSome_tile? (a : NDArray α) (reps : List Int) :
    (a.tile? reps).isSome ↔
      ∀ p ∈ (padLeft a.shape reps.length).zip
        (List.replicate (a.shape.length - reps.length) false ++ reps.map fun k => decide (k < 0)),
        p.2 = true → p.1 = 0 := by
  unfold tile?
  dsimp only
  split
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hall
    rw [List.any_eq_true] at h
    obtain ⟨⟨n, neg⟩, hp, hb⟩ := h
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hb
    have h0 := hall (n, neg) hp hb.1
    simp only at h0
    rcases hb.2 with hn | hs
    · exact hn h0
    · apply hs
      have hmem : n ∈ padLeft a.shape reps.length := (List.of_mem_zip hp).1
      simp only [padLeft, List.mem_append, List.mem_replicate] at hmem
      rcases hmem with ⟨-, rfl⟩ | hmem
      · simp at h0
      · subst h0
        exact size_eq_zero_of_mem hmem
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro p hp hneg
    rw [List.any_eq_true] at h
    refine Classical.byContradiction fun hne => h ⟨p, hp, by simp [hneg, hne]⟩

/-- `tile!` is `tile?` where it succeeds. -/
theorem tile!_eq {a b : NDArray α} {reps : List Int} (h : a.tile? reps = some b) :
    a.tile! reps = b := by
  simp [tile!, h]

end NDArray

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_repeat (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) :
    (a.repeat axis repeats h).shape = a.shape.set axis repeats.sum := by
  unfold «repeat»
  split
  · simp [repeatBy, size_repeatTable]
  · rename_i hk
    rw [List.set_eq_of_length_le (by lia)]

@[simp] theorem getElem_repeat (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) (j : List Nat) (hj : InBounds j (a.repeat axis repeats h).shape) :
    (a.repeat axis repeats h)[j] = a[j.set axis (locate repeats (j.getD axis 0)).1]'(repeat_inBounds h (by simpa using hj)) := by
  have hj' : InBounds j (a.shape.set axis repeats.sum) := by simpa using hj
  by_cases hk : axis < a.shape.length
  · have e : a.repeat axis repeats h = a.repeatBy axis hk (repeatTable repeats 0 #[])
        (repeatTable_lt h hk) := by
      unfold «repeat»; simp only [hk, ↓reduceDIte]
    have hl : axis < j.length := by rw [hj'.length_eq, List.length_set]; exact hk
    rw [getElem_of_eq e]
    unfold repeatBy
    rw [getElem_gatherAxis]
    refine getElem_congr ?_ _
    conv => rhs; rw [List.set_eq_take_append_cons_drop]
    simp only [hl, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
      flatIndex_take_one_drop hl, getElem_repeatTable, Array.size_empty, Nat.not_lt_zero,
      ↓reduceDIte, Nat.sub_zero, getD_eq_getElem' hl]
  · have e : a.repeat axis repeats h = a := by
      unfold «repeat»; simp only [hk, ↓reduceDIte]
    rw [getElem_of_eq e]
    refine getElem_congr ?_ _
    rw [List.set_eq_of_length_le]
    rw [hj'.length_eq, List.length_set]
    lia

/-- `repeat?` succeeds along a valid axis of an array with axes, with one nonnegative repetition per
position along the axis. -/
theorem repeat?_eq {a : NDArray α} {repeats : List Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (hpos : ∀ r ∈ repeats, 0 ≤ r)
    (hlen : (repeats.map Int.toNat).length = a.shape.getD k 0) :
    a.repeat? repeats (some ax) = some (a.repeat k (repeats.map Int.toNat) hlen) := by
  have hreps : (if repeats.length = 1 then List.replicate (a.shape.getD k 0) (repeats.headD 0)
      else repeats) = repeats := by
    split
    · rename_i h1
      match repeats, h1 with
      | [r], _ =>
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hlen
        rw [← hlen]; rfl
    · rfl
  have hany : (repeats.any fun x => decide (x < 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    have := hpos x hx
    simp only [decide_eq_true_eq]
    lia
  simp only [repeat?, hnd, ↓reduceIte, hk, Option.map_some, hreps, hany, Bool.false_eq_true, hlen,
    ↓reduceDIte]

/-- `repeat` with the same number `r` of repetitions for each position: position `i` along `axis`
of the result is position `i / r` of `a`. -/
theorem getElem_repeat_replicate (a : NDArray α) (axis r : Nat)
    (h : (List.replicate (a.shape.getD axis 0) r).length = a.shape.getD axis 0) (j : List Nat)
    (hj : InBounds j (a.repeat axis (List.replicate (a.shape.getD axis 0) r) h).shape) :
    (a.repeat axis (List.replicate (a.shape.getD axis 0) r) h)[j] =
      a[j.set axis (j.getD axis 0 / r)]'(by
        have := repeat_inBounds h (by simpa using hj)
        by_cases hax : axis < a.shape.length
        · have hlt : j.getD axis 0 < a.shape.getD axis 0 * r := by
            have hj' : InBounds j (a.shape.set axis (List.replicate (a.shape.getD axis 0) r).sum) := by
              simpa using hj
            have := hj'.getD_lt (k := axis) (by simpa using hax)
            simpa [List.sum_replicate_nat] using this
          rwa [locate_replicate hlt] at this
        · have hj' : InBounds j a.shape := by
            have := (show InBounds j (a.shape.set axis _) by simpa using hj)
            rwa [List.set_eq_of_length_le (by lia)] at this
          rwa [List.set_eq_of_length_le (by rw [hj'.length_eq]; lia)]) := by
  rw [getElem_repeat]
  by_cases hax : axis < a.shape.length
  · have hj' : InBounds j (a.shape.set axis (List.replicate (a.shape.getD axis 0) r).sum) := by
      simpa using hj
    have hlt : j.getD axis 0 < a.shape.getD axis 0 * r := by
      have := hj'.getD_lt (k := axis) (by simpa using hax)
      simpa [List.sum_replicate_nat] using this
    exact getElem_congr (by rw [locate_replicate hlt]) _
  · have hj' : InBounds j a.shape := by
      have := (show InBounds j (a.shape.set axis _) by simpa using hj)
      rwa [List.set_eq_of_length_le (by lia)] at this
    exact getElem_congr (by
      rw [List.set_eq_of_length_le (by rw [hj'.length_eq]; lia),
        List.set_eq_of_length_le (by rw [hj'.length_eq]; lia)]) _

/-- `repeat?` along a valid axis of an array with axes, with a single nonnegative repetition `r`:
each position is repeated `r` times. -/
theorem repeat?_single {a : NDArray α} {r : Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (hr : 0 ≤ r) :
    a.repeat? [r] (some ax) =
      some (a.repeat k (List.replicate (a.shape.getD k 0) r.toNat) (by simp)) := by
  have hany : ((List.replicate (a.shape.getD k 0) r).any fun x => decide (x < 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp only [decide_eq_true_eq]
    lia
  simp only [repeat?, hnd, ↓reduceIte, hk, Option.map_some, List.length_cons, List.length_nil,
    List.headD_cons, hany, Bool.false_eq_true, List.map_replicate, List.length_replicate,
    ↓reduceDIte]

/-- `repeat?` without an axis repeats the entries of the flattened array, with one nonnegative
repetition per entry. -/
theorem repeat?_none_eq {a : NDArray α} {repeats : List Int} (hpos : ∀ r ∈ repeats, 0 ≤ r)
    (hlen : (repeats.map Int.toNat).length = a.flatten.shape.getD 0 0) :
    a.repeat? repeats none = some (a.flatten.repeat 0 (repeats.map Int.toNat) hlen) := by
  have hreps : (if repeats.length = 1 then
      List.replicate (a.flatten.shape.getD 0 0) (repeats.headD 0) else repeats) = repeats := by
    split
    · rename_i h1
      match repeats, h1 with
      | [r], _ =>
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hlen
        rw [← hlen]; rfl
    · rfl
  have hany : (repeats.any fun x => decide (x < 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    have := hpos x hx
    simp only [decide_eq_true_eq]
    lia
  simp only [repeat?, hreps, hany, Bool.false_eq_true, ↓reduceIte, hlen, ↓reduceDIte]

/-- `repeat?` without an axis and with a single nonnegative repetition `r` repeats each entry of the
flattened array `r` times. -/
theorem repeat?_none_single {a : NDArray α} {r : Int} (hr : 0 ≤ r) :
    a.repeat? [r] none =
      some (a.flatten.repeat 0 (List.replicate (a.flatten.shape.getD 0 0) r.toNat) (by simp)) := by
  have hany : ((List.replicate (a.flatten.shape.getD 0 0) r).any fun x => decide (x < 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp only [decide_eq_true_eq]
    lia
  simp only [repeat?, List.length_cons, List.length_nil, ↓reduceIte, List.headD_cons, hany,
    Bool.false_eq_true, List.map_replicate, List.length_replicate, ↓reduceDIte]

/-- `repeat!` is `repeat?` where it succeeds. -/
theorem repeat!_eq {a b : NDArray α} {repeats : List Int} {axis : Option Int}
    (h : a.repeat? repeats axis = some b) : a.repeat! repeats axis = b := by
  simp [repeat!, h]

end NDArray

/-- The axes that `squeeze` removes without an axis argument have length `1`. -/
theorem reducedShape_map_beq_one : ∀ (s : Shape), ∀ n ∈ reducedShape (s.map (· == 1)) s, n = 1
  | [] => by simp [reducedShape]
  | n :: s => by
    intro x hx
    by_cases h : n = 1
    · simp only [List.map_cons, h, BEq.rfl, reducedShape, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact reducedShape_map_beq_one s x hx
    · have : (n == 1) = false := by simpa using h
      simp only [List.map_cons, this, reducedShape] at hx
      exact reducedShape_map_beq_one s x hx

/-- Without an axis argument, `squeeze` keeps the axes of length other than `1`. -/
theorem keptShape_map_beq_one : ∀ (s : Shape), keptShape (s.map (· == 1)) s = s.filter (· != 1)
  | [] => by simp [keptShape]
  | n :: s => by
    by_cases h : n = 1
    · simp [keptShape, h, keptShape_map_beq_one s]
    · have : (n == 1) = false := by simpa using h
      simp [keptShape, this, h, keptShape_map_beq_one s]

/-- Inserting `0`s at axes of length `1` keeps the row-major position. -/
theorem flatIndex_interleave_zeros : {m : List Bool} → {s : Shape} → {j : List Nat} →
    m.length = s.length → (∀ n ∈ reducedShape m s, n = 1) → InBounds j (keptShape m s) →
    flatIndex s (interleave m j (List.replicate (reducedShape m s).length 0)) =
      flatIndex (keptShape m s) j
  | false :: m, n :: s, x :: js, hl, h1, hj => by
    have h1' : ∀ k ∈ reducedShape m s, k = 1 := by simpa [reducedShape] using h1
    simp only [interleave, keptShape, reducedShape, flatIndex_cons_cons]
    rw [flatIndex_interleave_zeros (by simpa using hl) h1' hj.2,
      size_keptShape (by simpa using hl) h1']
  | true :: m, n :: s, js, hl, h1, hj => by
    have h1' : ∀ k ∈ reducedShape m s, k = 1 := fun k hk => h1 k (by simp [reducedShape, hk])
    simp only [interleave, keptShape, reducedShape, List.length_cons, List.replicate_succ,
      flatIndex_cons_cons, Nat.zero_mul, Nat.zero_add]
    exact flatIndex_interleave_zeros (by simpa using hl) h1' hj
  | [], [], [], _, _, _ => rfl
  | false :: _, _ :: _, [], _, _, hj => hj.elim
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, hj => hj.elim

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) : (a.squeeze m hm h1).shape = keptShape m a.shape := by rfl

@[simp] theorem getElem_squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) (j : List Nat) (hj : InBounds j (a.squeeze m hm h1).shape) :
    (a.squeeze m hm h1)[j] =
      a[interleave m j (List.replicate (reducedShape m a.shape).length 0)]'(squeeze_inBounds hm h1 (by simpa using hj)) := by
  have hj' : InBounds j (keptShape m a.shape) := hj
  have e : a.squeeze m hm h1 = a.reshape (keptShape m a.shape) (size_keptShape hm h1) := rfl
  rw [getElem_of_eq e, getElem_reshape]
  refine getElem_congr ?_ _
  rw [← flatIndex_interleave_zeros hm h1 hj', unflattenIndex_flatIndex (squeeze_inBounds hm h1 hj')]

/-- `squeeze?` succeeds on valid axes of length `1`. -/
theorem squeeze?_eq {a : NDArray α} {axes : List Int} {m : List Bool}
    (hm : axisMask a.ndim (some axes) = some m) (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) :
    a.squeeze? (some axes) = some (a.squeeze m (length_axisMask hm) h1) := by
  simp only [squeeze?]
  split
  · rename_i h; rw [hm] at h; cases h
  · rename_i m' h
    rw [hm] at h
    cases h
    split
    · rfl
    · contradiction

/-- Without an axis argument, `squeeze?` removes all the axes of length `1`. -/
theorem squeeze?_none (a : NDArray α) :
    a.squeeze? none = some (a.squeeze (a.shape.map (· == 1)) (by simp [ndim])
      (reducedShape_map_beq_one a.shape)) := by
  simp only [squeeze?]
  split
  · rfl
  · rename_i h; exact absurd (reducedShape_map_beq_one a.shape) h

/-- `squeeze?` with axes succeeds exactly when they are valid, distinct axes of length `1`. -/
theorem isSome_squeeze? (a : NDArray α) (axes : List Int) :
    (a.squeeze? (some axes)).isSome ↔
      ∃ m, axisMask a.ndim (some axes) = some m ∧ ∀ n ∈ reducedShape m a.shape, n = 1 := by
  cases hm : axisMask a.ndim (some axes) with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    simp only [squeeze?]
    split
    · simp
    · rename_i m h; rw [hm] at h; cases h
  | some m =>
    by_cases h1 : ∀ n ∈ reducedShape m a.shape, n = 1
    · rw [squeeze?_eq hm h1]
      simp only [Option.isSome_some, Option.some.injEq, exists_eq_left', true_iff]
      exact h1
    · simp only [Option.some.injEq, exists_eq_left', h1, iff_false]
      simp only [squeeze?]
      split
      · simp
      · rename_i m' h
        rw [hm] at h; cases h
        simp [h1]

/-- `squeeze!` is `squeeze?` where it succeeds. -/
theorem squeeze!_eq {a b : NDArray α} {axis : Option (List Int)} (h : a.squeeze? axis = some b) :
    a.squeeze! axis = b := by
  simp [squeeze!, h]

end NDArray

theorem flipIndex_flipIndex : {m : List Bool} → {s : Shape} → {i : List Nat} → InBounds i s →
    flipIndex m s (flipIndex m s i) = i
  | b :: m, n :: s, i :: is, h => by
    simp only [flipIndex, List.cons.injEq]
    refine ⟨?_, flipIndex_flipIndex h.2⟩
    have := h.1
    split <;> lia
  | [], _, _, _ => by simp [flipIndex]
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_flip (a : NDArray α) (m : List Bool) : (a.flip m).shape = a.shape := by
  unfold flip
  exact shape_gatherCert ..

@[simp] theorem getElem_flip (a : NDArray α) (m : List Bool) (j : List Nat)
    (hj : InBounds j (a.flip m).shape) :
    (a.flip m)[j] = a[flipIndex m a.shape j]'(inBounds_flipIndex (m := m) (s := a.shape) (by simpa using hj)) :=
  getElem_gatherCert ..

/-- Flipping twice along the same axes gives the array back. -/
@[simp] theorem flip_flip (a : NDArray α) (m : List Bool) : (a.flip m).flip m = a := by
  apply NDArray.ext (by simp)
  intro j hj _
  simp only [getElem_flip, shape_flip]
  exact getElem_congr (flipIndex_flipIndex (by simpa using hj)) _

theorem flip?_eq {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : a.flip? axis = some (a.flip m) := by
  simp [flip?, hm]

/-- `flip?` succeeds exactly on valid, distinct axes (or `none`). -/
theorem isSome_flip? (a : NDArray α) (axis : Option (List Int)) :
    (a.flip? axis).isSome ↔ (axisMask a.ndim axis).isSome := by
  simp [flip?]

/-- `flip!` is `flip?` where it succeeds. -/
theorem flip!_eq {a b : NDArray α} {axis : Option (List Int)} (h : a.flip? axis = some b) :
    a.flip! axis = b := by
  simp [flip!, h]

end NDArray

theorem rollNat_rollShift {n i : Nat} (t : Int) (hi : i < n) :
    rollNat (rollShift n t) n i = (((i : Int) - t) % (n : Int)).toNat := by
  have hn : (0 : Int) < n := by lia
  have h1 := Int.emod_nonneg t (by lia : (n : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos t hn
  have hdiv := Int.emod_add_ediv_mul t n
  have e : ((i : Int) - t) % n = ((i : Int) - t % n) % n := by
    conv => lhs; rw [← hdiv]
    have : (i : Int) - (t % n + t / n * n) = ((i : Int) - t % n) + n * (-(t / n)) := by
      rw [Int.mul_neg, Int.mul_comm]; lia
    rw [this, Int.add_mul_emod_self_left]
  unfold rollNat rollShift
  rw [e]
  generalize t % n = r at *
  split
  · have : ((i : Int) - r) % n = (i : Int) - r + n := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by lia) (by lia)
    rw [this]
    lia
  · have : ((i : Int) - r) % n = (i : Int) - r := Int.emod_eq_of_lt (by lia) (by lia)
    rw [this]
    lia

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) :
    (a.rollAxis k hk t).shape = a.shape := by
  unfold rollAxis
  dsimp only
  split <;> rfl

@[simp] theorem shape_rollSlabs (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size)
    (hs : s ≤ L) : (a.rollSlabs P L s h hs).shape = a.shape := by rfl

theorem getElem_toArray_rollSlabs (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size)
    (hs : s ≤ L) (k : Nat) (hk : k < (a.rollSlabs P L s h hs).toArray.size) :
    (a.rollSlabs P L s h hs).toArray[k] = a.toArray[k / L * L + rollNat s L (k % L)]'(by
      have hk' : k < P * L := by simpa [rollSlabs, h] using hk
      rw [size_toArray, ← h]
      have := slab_bound (o := rollNat s L (k % L)) (len := 1) (Nat.le_refl (P * L))
        (Storage.div_lt_of_lt_mul' hk') (by
          have := Storage.mod_lt_of_lt_mul' hk'
          unfold rollNat; split <;> lia)
      lia) := by
  unfold rollSlabs
  simp only [NDArray.toArray, Storage.toArray_rollRows, Array.getElem_ofFn]

/-- A roll by `s * B` of entries read by blocks of `B` is a roll by `s` of the blocks. -/
theorem rollNat_mul {s n x B b : Nat} (hs : s ≤ n) (hb : b < B) :
    rollNat (s * B) (n * B) (x * B + b) = rollNat s n x * B + b := by
  unfold rollNat
  by_cases h : x < s
  · have h1 : x * B + b < s * B := by
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      generalize x * B = u at *
      generalize s * B = v at *
      lia
    simp only [h1, h, ↓reduceIte]
    rw [Nat.add_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right B hs
    generalize x * B = u at *
    generalize s * B = v at *
    generalize n * B = w at *
    lia
  · have h1 : ¬ x * B + b < s * B := by
      have := Nat.mul_le_mul_right B (Nat.le_of_not_lt h)
      lia
    simp only [h1, h, ↓reduceIte]
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right B (Nat.le_of_not_lt h)
    generalize x * B = u at *
    generalize s * B = v at *
    lia

theorem rollAxis_inBounds {a : NDArray α} {k : Nat} (hk : k < a.shape.length) {j : List Nat}
    (hj : InBounds j a.shape) {x : Nat} (hx : x < a.shape[k]'hk) : InBounds (j.set k x) a.shape := by
  have := hj.set (k := k) hx
  rwa [List.set_getElem_self] at this

theorem getElem_rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollAxis k hk t).shape) :
    (a.rollAxis k hk t)[j] = a[j.set k (rollNat (rollShift (a.shape[k]'hk) t) (a.shape[k]'hk)
      (j[k]'(by rw [hj.length_eq, shape_rollAxis]; exact hk)))]'(by
      have hj' : InBounds j a.shape := by simpa using hj
      have hl : k < j.length := by rw [hj'.length_eq]; exact hk
      exact rollAxis_inBounds hk hj' (rollNat_lt (rollShift_lt (by
        have := hj'.getElem_lt k hl; lia) t) (hj'.getElem_lt k hl))) := by
  have hj' : InBounds j a.shape := by simpa using hj
  have hl : k < j.length := by rw [hj'.length_eq]; exact hk
  have hjk : j[k] < a.shape[k] := hj'.getElem_lt k hl
  by_cases h0 : 0 < a.shape[k]'hk ∧ rollShift (a.shape[k]'hk) t ≠ 0
  · have e : a.rollAxis k hk t = a.rollAxisBy k hk (a.shape[k]'hk) (rollShift (a.shape[k]'hk) t)
        rfl (rollShift_lt h0.1 t) := by
      unfold rollAxis; simp only [h0, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    have hs := rollShift_lt h0.1 t
    have hj2 : InBounds j (a.shape.set k a.shape[k]) := by rw [List.set_getElem_self]; exact hj'
    have hb := hj2.take_drop_of_set hk
    have hB := flatIndex_lt hb.2
    have hsplit := flatIndex_eq_set hk hj'.length_eq
    rw [getElem_of_eq e, getElem_eq_toArray, getElem_eq_toArray]
    unfold rollAxisBy
    rw [getElem_toArray_rollSlabs]
    congr 1
    have hr : j[k] * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1)) <
        a.shape[k] * Shape.size (a.shape.drop (k + 1)) := by
      have := gatherAxis_off_bound (B := Shape.size (a.shape.drop (k + 1))) hjk
      lia
    have e1 : flatIndex a.shape j =
        flatIndex (a.shape.take k) (j.take k) * (a.shape[k] * Shape.size (a.shape.drop (k + 1))) +
          (j[k] * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))) := by
      rw [hsplit, Nat.add_assoc]
    simp only [shape_rollSlabs]
    rw [e1, div_of_mul_add hr, mod_of_mul_add hr, rollNat_mul (Nat.le_of_lt hs) hB]
    generalize rollNat (rollShift a.shape[k] t) a.shape[k] j[k] = x
    conv => rhs; rw [← List.set_getElem_self (as := a.shape) hk]
    rw [flatIndex_set_set hk hj'.length_eq, Nat.add_assoc]
  · have e : a.rollAxis k hk t = a := by unfold rollAxis; simp only [h0, ↓reduceDIte]
    rw [getElem_of_eq e]
    refine getElem_congr ?_ _
    have h0' : rollShift (a.shape[k]'hk) t = 0 := by
      by_cases hn : 0 < a.shape[k]'hk
      · exact Classical.byContradiction fun h => h0 ⟨hn, h⟩
      · lia
    simp only [h0', rollNat, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.set_getElem_self]

theorem shape_rollFrom : (ts : List Int) → (k : Nat) → (a : NDArray α) → (a.rollFrom ts k).shape = a.shape
  | [], _, _ => rfl
  | t :: ts, k, a => by
    unfold rollFrom
    dsimp only
    split
    · rw [shape_rollAxis, shape_rollFrom ts (k + 1)]
    · exact shape_rollFrom ts (k + 1) a

theorem rollFrom_inBounds {s : Shape} {ts : List Int} {k : Nat} {j : List Nat} (hj : InBounds j s) :
    InBounds (j.take k ++ rollIndex ts (s.drop k) (j.drop k)) s := by
  have hl : (j.take k).length = (s.take k).length := by simp [hj.length_eq]
  have h := hj
  rw [← List.take_append_drop k j, ← List.take_append_drop k s] at h
  have := inBounds_append (h.append_left hl) (inBounds_rollIndex (ts := ts) (h.append_right hl))
  rwa [List.take_append_drop] at this

theorem getElem_rollFrom : (ts : List Int) → (k : Nat) → (a : NDArray α) → (j : List Nat) →
    (hj : InBounds j (a.rollFrom ts k).shape) →
    (a.rollFrom ts k)[j] = a[j.take k ++ rollIndex ts (a.shape.drop k) (j.drop k)]'(
      rollFrom_inBounds (by simpa [shape_rollFrom] using hj))
  | [], k, a, j, hj => by
    have hj' : InBounds j a.shape := hj
    refine getElem_congr ?_ _
    cases hd : a.shape.drop k <;> simp [rollIndex]
  | t :: ts, k, a, j, hj => by
    have hj' : InBounds j a.shape := by simpa [shape_rollFrom] using hj
    by_cases hk : k < (a.rollFrom ts (k + 1)).shape.length
    · have e : a.rollFrom (t :: ts) k = (a.rollFrom ts (k + 1)).rollAxis k hk t := by
        rw [rollFrom.eq_2]; simp only [hk, ↓reduceDIte]
      have hk' : k < a.shape.length := by simpa [shape_rollFrom] using hk
      have hl : k < j.length := by rw [hj'.length_eq]; exact hk'
      have hjk : j[k] < a.shape[k] := hj'.getElem_lt k hl
      rw [getElem_of_eq e, getElem_rollAxis, getElem_rollFrom ts (k + 1)]
      refine getElem_congr ?_ _
      simp only [shape_rollFrom]
      rw [rollNat_rollShift t hjk, List.set_eq_take_append_cons_drop]
      simp only [hl, ↓reduceIte]
      have hA : (j.take k).length = k := by simp; lia
      have h1 : (j.take k).drop (k + 1) = [] := List.drop_eq_nil_of_le (by lia)
      have h2 : (j.take k).take (k + 1) = j.take k := List.take_of_length_le (by lia)
      rw [List.take_append, List.drop_append, hA, h1, h2, show k + 1 - k = 1 by lia,
        List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons hk']
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append, rollIndex, List.append_assoc, List.singleton_append]
    · have e : a.rollFrom (t :: ts) k = a.rollFrom ts (k + 1) := by
        rw [rollFrom.eq_2]; simp only [hk, ↓reduceDIte]
      have hk' : a.shape.length ≤ k := by simp [shape_rollFrom] at hk; lia
      rw [getElem_of_eq e, getElem_rollFrom ts (k + 1)]
      refine getElem_congr ?_ _
      rw [List.drop_eq_nil_of_le (by lia : a.shape.length ≤ k + 1),
        List.drop_eq_nil_of_le (by rw [hj'.length_eq]; lia : j.length ≤ k + 1),
        List.drop_eq_nil_of_le hk', List.drop_eq_nil_of_le (by rw [hj'.length_eq]; lia : j.length ≤ k),
        List.take_of_length_le (by rw [hj'.length_eq]; lia),
        List.take_of_length_le (by rw [hj'.length_eq]; lia)]
      cases ts <;> simp [rollIndex]

@[simp] theorem shape_roll (a : NDArray α) (shifts : List Int) : (a.roll shifts).shape = a.shape :=
  shape_rollFrom shifts 0 a

@[simp] theorem getElem_roll (a : NDArray α) (shifts : List Int) (j : List Nat)
    (hj : InBounds j (a.roll shifts).shape) :
    (a.roll shifts)[j] = a[rollIndex shifts a.shape j]'(inBounds_rollIndex (ts := shifts) (s := a.shape) (by simpa using hj)) := by
  rw [getElem_of_eq (show a.roll shifts = a.rollFrom shifts 0 from rfl), getElem_rollFrom]
  exact getElem_congr (by simp) _

@[simp] theorem shape_rollFlat (a : NDArray α) (t : Int) : (a.rollFlat t).shape = a.shape := by
  unfold rollFlat
  dsimp only
  split <;> rfl

@[simp] theorem getElem_rollFlat (a : NDArray α) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollFlat t).shape) :
    (a.rollFlat t)[j] = a[rollFlatIndex a.shape t j]'(inBounds_rollFlatIndex (s := a.shape) (t := t) (by simpa using hj)) := by
  have hj' : InBounds j a.shape := by simpa using hj
  have hk := flatIndex_lt hj'
  have hn : 0 < a.shape.size := by lia
  have e : a.rollFlat t = a.rollFlatBy a.shape.size (rollShift a.shape.size t) rfl
      (rollShift_lt hn t) := by
    unfold rollFlat; simp only [hn, ↓reduceDIte]
  rw [getElem_of_eq e, getElem_eq_toArray, getElem_eq_toArray]
  unfold rollFlatBy
  rw [getElem_toArray_rollSlabs]
  congr 1
  simp only [shape_rollSlabs]
  rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, rollFlatIndex, flatIndex_unflattenIndex (roll_lt t hk),
    rollNat_rollShift t hk]
  simp

theorem roll?_none (a : NDArray α) (shift : List Int) : a.roll? shift none = some (a.rollFlat shift.sum) := by rfl

/-- `roll?` succeeds on valid axes with one shift each. -/
theorem roll?_eq {a : NDArray α} {shift axes : List Int} {ks : List Nat} (hnd : a.ndim ≠ 0)
    (hks : axes.mapM (normalizeAxis a.ndim) = some ks) (hlen : shift.length = ks.length) :
    a.roll? shift (some axes) = some (a.roll (rollShifts a.ndim (shift.zip ks))) := by
  simp only [roll?, hks, hlen, ↓reduceIte, hnd]

/-- The pairs of a shift and an axis of `roll?`, from the shifts and the normalized axes, as NumPy
broadcasts them: lists of the same length are paired, and a single shift (or a single axis) goes
with every axis (or every shift). `none` when the lengths do not broadcast. -/
@[expose] def rollPairs (shift : List Int) (axes : List Nat) : Option (List (Int × Nat)) :=
  if shift.length = axes.length then some (shift.zip axes)
  else if shift.length = 1 then some (axes.map fun ax => (shift.headD 0, ax))
  else if axes.length = 1 then some (shift.map fun t => (t, axes.headD 0))
  else none

/-- `rollPairs` succeeds exactly when the lengths broadcast. -/
theorem isSome_rollPairs (shift : List Int) (axes : List Nat) :
    (rollPairs shift axes).isSome ↔
      shift.length = axes.length ∨ shift.length = 1 ∨ axes.length = 1 := by
  unfold rollPairs
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

/-- `roll?` with axes: the axes are normalized, paired with the shifts by `rollPairs`, and the
total shift of each axis is rolled; `none` for a 0-dimensional array, as NumPy. -/
theorem roll?_some (a : NDArray α) (shift axes : List Int) :
    a.roll? shift (some axes) =
      (axes.mapM (normalizeAxis a.ndim)).bind fun ks => (rollPairs shift ks).bind fun pairs =>
        if a.ndim = 0 then none else some (a.roll (rollShifts a.ndim pairs)) := by
  simp only [roll?]
  cases axes.mapM (normalizeAxis a.ndim) with
  | none => rfl
  | some ks =>
    simp only [Option.bind_some]
    cases hp : rollPairs shift ks with
    | none =>
      unfold rollPairs at hp
      rw [hp]
      rfl
    | some pairs =>
      unfold rollPairs at hp
      rw [hp]
      rfl

/-- `roll?` on valid axes whose number broadcasts with the number of shifts rolls `a` by the total
shift of each axis. -/
theorem roll?_eq_of_rollPairs {a : NDArray α} {shift axes : List Int} {ks : List Nat}
    {pairs : List (Int × Nat)} (hnd : a.ndim ≠ 0) (hks : axes.mapM (normalizeAxis a.ndim) = some ks)
    (hp : rollPairs shift ks = some pairs) :
    a.roll? shift (some axes) = some (a.roll (rollShifts a.ndim pairs)) := by
  simp [roll?_some, hks, hp, hnd]

/-- `roll?` with axes succeeds exactly on an array with axes, valid axes, and numbers of shifts and
axes that broadcast. Without axes, it always succeeds (`roll?_none`). -/
theorem isSome_roll? (a : NDArray α) (shift axes : List Int) :
    (a.roll? shift (some axes)).isSome ↔ a.ndim ≠ 0 ∧ ∃ ks, axes.mapM (normalizeAxis a.ndim) = some ks ∧
      (shift.length = ks.length ∨ shift.length = 1 ∨ ks.length = 1) := by
  rw [roll?_some]
  cases hks : axes.mapM (normalizeAxis a.ndim) with
  | none => simp
  | some ks =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left', ← isSome_rollPairs]
    cases hp : rollPairs shift ks with
    | none => simp
    | some pairs => by_cases hnd : a.ndim = 0 <;> simp [hnd]

/-- `roll!` is `roll?` where it succeeds. -/
theorem roll!_eq {a b : NDArray α} {shift : List Int} {axis : Option (List Int)}
    (h : a.roll? shift axis = some b) : a.roll! shift axis = b := by
  simp [roll!, h]

/-- On valid axes, `moveaxes?` is `permuteDims?` with the permutation of NumPy's `moveaxis`. -/
theorem moveaxes?_eq {a : NDArray α} {source destination : List Int} {src dst : List Nat}
    (hs : source.mapM (normalizeAxis a.ndim) = some src)
    (hd : destination.mapM (normalizeAxis a.ndim) = some dst)
    (h : src.Nodup ∧ dst.Nodup ∧ src.length = dst.length) :
    a.moveaxes? source destination = a.permuteDims? (moveaxesPerm a.ndim src dst) := by
  simp only [moveaxes?, hs, hd, h, and_self, ↓reduceIte]

/-- `moveaxes!` is `moveaxes?` where it succeeds. -/
theorem moveaxes!_eq {a b : NDArray α} {source destination : List Int}
    (h : a.moveaxes? source destination = some b) : a.moveaxes! source destination = b := by
  simp [moveaxes!, h]

end NDArray

/-! ### Inserting at increasing positions -/

section InsertIdx

variable {β : Type u}

/-- Insertions at increasing positions `p.1`, each at most the length of the list at that point,
starting from a list of length `n`. -/
@[expose] def InsertFeasible (ps : List (Nat × β)) (n : Nat) : Prop :=
  ps.Pairwise (fun p q => p.1 < q.1) ∧ ∀ k (hk : k < ps.length), (ps[k]).1 ≤ n + k

/-- Feasible insertions stay feasible after the first one. -/
theorem InsertFeasible.tail {p : Nat × β} {ps : List (Nat × β)} {n : Nat}
    (h : InsertFeasible (p :: ps) n) : InsertFeasible ps (n + 1) :=
  ⟨(List.pairwise_cons.1 h.1).2, fun k hk => by
    have := h.2 (k + 1) (by simpa using hk)
    simp only [List.getElem_cons_succ] at this
    lia⟩

/-- Feasible insertions add one entry each. -/
theorem length_foldl_insertIdx : ∀ (ps : List (Nat × β)) (base : List β),
    InsertFeasible ps base.length →
    (ps.foldl (fun l p => l.insertIdx p.1 p.2) base).length = base.length + ps.length
  | [], base, _ => by simp
  | p :: ps, base, h => by
    have hp : p.1 ≤ base.length := by
      have := h.2 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at this
      exact this
    have hl : (base.insertIdx p.1 p.2).length = base.length + 1 :=
      List.length_insertIdx_of_le_length hp _
    simp only [List.foldl_cons, List.length_cons]
    rw [length_foldl_insertIdx ps _ (by rw [hl]; exact h.tail), hl]
    lia

/-- Feasible insertions give a permutation of the list followed by the inserted entries. -/
theorem perm_foldl_insertIdx : ∀ (ps : List (Nat × β)) (base : List β),
    InsertFeasible ps base.length →
    (ps.foldl (fun l p => l.insertIdx p.1 p.2) base).Perm (base ++ ps.map (·.2))
  | [], base, _ => by simp
  | p :: ps, base, h => by
    have hp : p.1 ≤ base.length := by
      have := h.2 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at this
      exact this
    have hl : (base.insertIdx p.1 p.2).length = base.length + 1 :=
      List.length_insertIdx_of_le_length hp _
    simp only [List.foldl_cons, List.map_cons]
    refine (perm_foldl_insertIdx ps _ (by rw [hl]; exact h.tail)).trans ?_
    refine ((List.perm_insertIdx _ _ hp).append_right _).trans ?_
    exact List.perm_middle.symm

/-- Feasible insertions keep the entries before all the insertion positions. -/
theorem getElem?_foldl_insertIdx_of_lt : ∀ (ps : List (Nat × β)) (base : List β),
    InsertFeasible ps base.length → ∀ i, (∀ p ∈ ps, i < p.1) →
    (ps.foldl (fun l p => l.insertIdx p.1 p.2) base)[i]? = base[i]?
  | [], base, _, _, _ => by simp
  | p :: ps, base, h, i, hi => by
    have hp : p.1 ≤ base.length := by
      have := h.2 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at this
      exact this
    have hl : (base.insertIdx p.1 p.2).length = base.length + 1 :=
      List.length_insertIdx_of_le_length hp _
    simp only [List.foldl_cons]
    rw [getElem?_foldl_insertIdx_of_lt ps _ (by rw [hl]; exact h.tail) i
      (fun q hq => hi q (List.mem_cons_of_mem _ hq))]
    exact List.getElem?_insertIdx_of_lt (hi p List.mem_cons_self)

/-- After feasible insertions at increasing positions, each inserted entry is at its position. -/
theorem getElem?_foldl_insertIdx_of_mem : ∀ (ps : List (Nat × β)) (base : List β),
    InsertFeasible ps base.length → ∀ q ∈ ps,
    (ps.foldl (fun l p => l.insertIdx p.1 p.2) base)[q.1]? = some q.2
  | [], _, _, _, hq => by simp at hq
  | p :: ps, base, h, q, hq => by
    have hp : p.1 ≤ base.length := by
      have := h.2 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at this
      exact this
    have hl : (base.insertIdx p.1 p.2).length = base.length + 1 :=
      List.length_insertIdx_of_le_length hp _
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [getElem?_foldl_insertIdx_of_lt ps _ (by rw [hl]; exact h.tail) q.1
        (fun r hr => (List.pairwise_cons.1 h.1).1 r hr)]
      rw [List.getElem?_insertIdx_self]
      simp [hp]
    · exact getElem?_foldl_insertIdx_of_mem ps _ (by rw [hl]; exact h.tail) q hq

/-- Inserting an entry that the filter rejects does not change the filtered list. -/
theorem filter_insertIdx_of_not {q : β → Bool} {x : β} (hx : q x = false) (l : List β) (i : Nat) :
    (l.insertIdx i x).filter q = l.filter q := by
  by_cases hi : i ≤ l.length
  · rw [insertIdx_eq_take_cons_drop hi, List.filter_append, List.filter_cons, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← List.filter_append, List.take_append_drop]
  · rw [List.insertIdx_of_length_lt (by lia)]

/-- Inserting entries that the filter rejects does not change the filtered list. -/
theorem filter_foldl_insertIdx {q : β → Bool} : ∀ (ps : List (Nat × β)) (base : List β),
    (∀ p ∈ ps, q p.2 = false) →
    (ps.foldl (fun l p => l.insertIdx p.1 p.2) base).filter q = base.filter q
  | [], _, _ => rfl
  | p :: ps, base, h => by
    simp only [List.foldl_cons]
    rw [filter_foldl_insertIdx ps _ (fun r hr => h r (List.mem_cons_of_mem _ hr)),
      filter_insertIdx_of_not (h p List.mem_cons_self)]

end InsertIdx

/-! ### `moveaxesPerm` -/

namespace NDArray

/-- In a strictly increasing list of numbers below `n`, the entry `k` leaves room for the
`length - k` entries from it on. -/
theorem getElem_add_le_of_pairwise_lt {l : List Nat} {n : Nat} (hl : l.Pairwise (· < ·))
    (hn : ∀ x ∈ l, x < n) (k : Nat) (hk : k < l.length) : l[k] + (l.length - k) ≤ n := by
  have step : ∀ j, (hj : k + j < l.length) → l[k] + j ≤ l[k + j] := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by lia)
      have h2 : l[k + j] < l[k + j + 1] :=
        List.pairwise_iff_getElem.1 hl (k + j) (k + j + 1) (by lia) hj (by lia)
      have e : k + (j + 1) = k + j + 1 := by lia
      simp only [e]
      lia
  have h1 := step (l.length - 1 - k) (by lia)
  have h2 := hn _ (List.getElem_mem (show k + (l.length - 1 - k) < l.length by lia))
  lia

/-- The pairs of destinations and sources of `moveaxesPerm`, sorted by destination. -/
abbrev moveaxesPairs (src dst : List Nat) : List (Nat × Nat) :=
  (dst.zip src).mergeSort fun p q => p.1 ≤ q.1

/-- The sorted pairs are a permutation of the pairs. -/
theorem moveaxesPairs_perm (src dst : List Nat) : (moveaxesPairs src dst).Perm (dst.zip src) :=
  List.mergeSort_perm _ _

/-- The destinations of the sorted pairs are a permutation of `dst`. -/
theorem map_fst_moveaxesPairs_perm {src dst : List Nat} (hl : src.length = dst.length) :
    ((moveaxesPairs src dst).map (·.1)).Perm dst := by
  have := (moveaxesPairs_perm src dst).map (·.1)
  rwa [List.map_fst_zip (by lia)] at this

/-- The sources of the sorted pairs are a permutation of `src`. -/
theorem map_snd_moveaxesPairs_perm {src dst : List Nat} (hl : src.length = dst.length) :
    ((moveaxesPairs src dst).map (·.2)).Perm src := by
  have := (moveaxesPairs_perm src dst).map (·.2)
  rwa [List.map_snd_zip (by lia)] at this

/-- For distinct destinations, the sorted pairs have increasing destinations. -/
theorem pairwise_moveaxesPairs {src dst : List Nat} (hl : src.length = dst.length)
    (hd : dst.Nodup) : (moveaxesPairs src dst).Pairwise (fun p q => p.1 < q.1) := by
  have hle := List.pairwise_mergeSort (le := fun p q : Nat × Nat => decide (p.1 ≤ q.1))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; lia)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; lia) (dst.zip src)
  have hne : (moveaxesPairs src dst).Pairwise (fun p q => p.1 ≠ q.1) := by
    have := (map_fst_moveaxesPairs_perm hl).nodup_iff.2 hd
    rwa [List.Nodup, List.pairwise_map] at this
  refine (hle.and hne).imp ?_
  intro a b ⟨h1, h2⟩
  simp only [decide_eq_true_eq] at h1
  lia

/-- The axes of `n` that `moveaxesPerm` does not move, in increasing order. -/
abbrev moveaxesBase (n : Nat) (src : List Nat) : List Nat := (List.range n).filter fun x => x ∉ src

/-- The axes not in `src`, followed by `src`, are a permutation of the axes. -/
theorem moveaxesBase_append_perm {n : Nat} {src : List Nat} (hs : src.Nodup) (hn : ∀ x ∈ src, x < n) :
    (moveaxesBase n src ++ src).Perm (List.range n) := by
  refine List.Perm.trans ?_ (List.filter_append_perm (fun x => decide (x ∉ src)) (List.range n))
  refine List.Perm.append_left _ ?_
  rw [List.perm_ext_iff_of_nodup hs (List.nodup_range.filter _)]
  intro x
  simp only [List.mem_filter, List.mem_range, decide_not, Bool.not_not, decide_eq_true_eq]
  exact ⟨fun h => ⟨hn x h, h⟩, fun h => h.2⟩

/-- There are `n - src.length` axes not in `src`. -/
theorem length_moveaxesBase {n : Nat} {src : List Nat} (hs : src.Nodup) (hn : ∀ x ∈ src, x < n) :
    (moveaxesBase n src).length = n - src.length := by
  have := (moveaxesBase_append_perm hs hn).length_eq
  simp only [List.length_append, List.length_range] at this
  lia

/-- On valid axes, NumPy's insertions of `moveaxis` are feasible. -/
theorem insertFeasible_moveaxesPairs {n : Nat} {src dst : List Nat} (hs : src.Nodup) (hd : dst.Nodup)
    (hl : src.length = dst.length) (hsn : ∀ x ∈ src, x < n) (hdn : ∀ x ∈ dst, x < n) :
    InsertFeasible (moveaxesPairs src dst) (moveaxesBase n src).length := by
  refine ⟨pairwise_moveaxesPairs hl hd, fun k hk => ?_⟩
  rw [length_moveaxesBase hs hsn]
  have hlen : (moveaxesPairs src dst).length = src.length := by
    rw [(moveaxesPairs_perm src dst).length_eq]; simp; lia
  have hinc : ((moveaxesPairs src dst).map (·.1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]; exact pairwise_moveaxesPairs hl hd
  have hbound : ∀ x ∈ (moveaxesPairs src dst).map (·.1), x < n := fun x hx =>
    hdn x ((map_fst_moveaxesPairs_perm hl).mem_iff.1 hx)
  have := getElem_add_le_of_pairwise_lt hinc hbound k (by simpa using hk)
  simp only [List.getElem_map, List.length_map] at this
  have hm : src.length ≤ n := by
    have := (moveaxesBase_append_perm hs hsn).length_eq
    simp at this; lia
  lia

/-- `moveaxesPerm` inserts the sorted pairs into the axes not in `src`. -/
theorem moveaxesPerm_eq (n : Nat) (src dst : List Nat) :
    moveaxesPerm n src dst =
      (moveaxesPairs src dst).foldl (fun l p => l.insertIdx p.1 p.2) (moveaxesBase n src) := by
  rfl

/-- On valid axes (distinct sources, distinct destinations, as many of each, all below `n`),
`moveaxesPerm n src dst` is a permutation of the `n` axes. -/
theorem isPermutation_moveaxesPerm {n : Nat} {src dst : List Nat} (hs : src.Nodup) (hd : dst.Nodup)
    (hl : src.length = dst.length) (hsn : ∀ x ∈ src, x < n) (hdn : ∀ x ∈ dst, x < n) :
    IsPermutation (moveaxesPerm n src dst) n := by
  rw [moveaxesPerm_eq]
  refine (perm_foldl_insertIdx _ _ (insertFeasible_moveaxesPairs hs hd hl hsn hdn)).trans ?_
  exact ((map_snd_moveaxesPairs_perm hl).append_left _).trans (moveaxesBase_append_perm hs hsn)

/-- On valid axes, `moveaxesPerm n src dst` puts the axis `src[t]` at position `dst[t]`. -/
theorem getElem?_moveaxesPerm {n : Nat} {src dst : List Nat} (hs : src.Nodup) (hd : dst.Nodup)
    (hl : src.length = dst.length) (hsn : ∀ x ∈ src, x < n) (hdn : ∀ x ∈ dst, x < n) {t : Nat}
    (ht : t < src.length) :
    (moveaxesPerm n src dst)[dst[t]'(by lia)]? = some src[t] := by
  rw [moveaxesPerm_eq]
  have hmem : (dst[t]'(by lia), src[t]) ∈ moveaxesPairs src dst := by
    rw [(moveaxesPairs_perm src dst).mem_iff]
    have : (dst.zip src)[t]'(by simp; lia) = (dst[t]'(by lia), src[t]) := List.getElem_zip
    rw [← this]
    exact List.getElem_mem _
  exact getElem?_foldl_insertIdx_of_mem _ _ (insertFeasible_moveaxesPairs hs hd hl hsn hdn) _ hmem

/-- `moveaxesPerm n src dst` keeps the axes not in `src` in increasing order. -/
theorem filter_moveaxesPerm (n : Nat) (src dst : List Nat) :
    (moveaxesPerm n src dst).filter (fun x => x ∉ src) = (List.range n).filter fun x => x ∉ src := by
  rw [moveaxesPerm_eq, filter_foldl_insertIdx]
  · simp [List.filter_filter]
  · intro p hp
    have := (List.of_mem_zip ((moveaxesPairs_perm src dst).mem_iff.1 hp)).2
    simp [this]

/-- The axes normalized by `normalizeAxis n` are below `n`. -/
theorem lt_of_mem_of_mapM_normalizeAxis {n : Nat} :
    ∀ {axes : List Int} {ks : List Nat}, axes.mapM (normalizeAxis n) = some ks → ∀ x ∈ ks, x < n
  | [], ks, h => by
    simp only [List.mapM_nil] at h
    cases h
    simp
  | y :: ys, ks, h => by
    rw [List.mapM_cons] at h
    cases hy : normalizeAxis n y with
    | none => simp [hy] at h
    | some b =>
      cases hys : ys.mapM (normalizeAxis n) with
      | none => simp [hy, hys] at h
      | some bs =>
        simp only [hy, hys, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact normalizeAxis_lt hy
        · exact lt_of_mem_of_mapM_normalizeAxis hys x hx

/-- The source multi-index of `moveaxes`: its coordinate `src[t]` is the coordinate `dst[t]` of
`j`. -/
theorem getElem?_permuteSource_moveaxesPerm {n : Nat} {src dst : List Nat} (hs : src.Nodup)
    (hd : dst.Nodup) (hl : src.length = dst.length) (hsn : ∀ x ∈ src, x < n)
    (hdn : ∀ x ∈ dst, x < n) {j : List Nat} (hj : j.length = n) {t : Nat} (ht : t < src.length) :
    (permuteSource (moveaxesPerm n src dst) n j)[src[t]]? = j[dst[t]'(by lia)]? := by
  have hp := isPermutation_moveaxesPerm hs hd hl hsn hdn
  have hg := getElem?_moveaxesPerm hs hd hl hsn hdn ht
  have hk : dst[t]'(by lia) < (moveaxesPerm n src dst).length := by
    rw [hp.length_eq]; exact hdn _ (List.getElem_mem _)
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hg
  have := getElem_permuteSource hp hj hk
  simp only [hg] at this
  rw [List.getElem?_eq_getElem (by simp; exact hsn _ (List.getElem_mem _)), this,
    List.getElem?_eq_getElem]

variable {α : Type u} [Storage α]

/-- `moveaxes?` succeeds exactly when the source and destination axes are valid (possibly
negative), distinct, and as many. -/
theorem isSome_moveaxes? (a : NDArray α) (source destination : List Int) :
    (a.moveaxes? source destination).isSome ↔ ∃ src dst,
      source.mapM (normalizeAxis a.ndim) = some src ∧
      destination.mapM (normalizeAxis a.ndim) = some dst ∧
      src.Nodup ∧ dst.Nodup ∧ src.length = dst.length := by
  cases hs : source.mapM (normalizeAxis a.ndim) with
  | none => simp [moveaxes?, hs]
  | some src =>
    cases hd : destination.mapM (normalizeAxis a.ndim) with
    | none => simp [moveaxes?, hs, hd]
    | some dst =>
      by_cases h : src.Nodup ∧ dst.Nodup ∧ src.length = dst.length
      · rw [moveaxes?_eq hs hd h, permuteDims?_eq (isPermutation_moveaxesPerm h.1 h.2.1 h.2.2
          (lt_of_mem_of_mapM_normalizeAxis hs) (lt_of_mem_of_mapM_normalizeAxis hd))]
        simp only [Option.isSome_some, Option.some.injEq, true_iff]
        exact ⟨src, dst, rfl, rfl, h⟩
      · simp only [moveaxes?, hs, hd, h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
          Option.some.injEq, false_iff]
        rintro ⟨_, _, rfl, rfl, h'⟩
        exact h h'

/-- On valid axes, `moveaxes?` is `permuteDims` with `moveaxesPerm`, which puts the axis `src[t]`
at position `dst[t]` (`getElem?_moveaxesPerm`) and keeps the other axes in order
(`filter_moveaxesPerm`). -/
theorem moveaxes?_eq_permuteDims {a : NDArray α} {source destination : List Int} {src dst : List Nat}
    (hs : source.mapM (normalizeAxis a.ndim) = some src)
    (hd : destination.mapM (normalizeAxis a.ndim) = some dst)
    (h : src.Nodup ∧ dst.Nodup ∧ src.length = dst.length) :
    a.moveaxes? source destination = some (a.permuteDims (moveaxesPerm a.ndim src dst)
      (isPermutation_moveaxesPerm h.1 h.2.1 h.2.2 (lt_of_mem_of_mapM_normalizeAxis hs)
        (lt_of_mem_of_mapM_normalizeAxis hd))) := by
  rw [moveaxes?_eq hs hd h, permuteDims?_eq]

/-- The shape of a successful `moveaxes?`: the axis `dst[t]` of the result is the axis `src[t]` of
`a`. -/
theorem getElem?_shape_of_moveaxes?_eq_some {a b : NDArray α} {source destination : List Int}
    {src dst : List Nat} (h : a.moveaxes? source destination = some b)
    (hs : source.mapM (normalizeAxis a.ndim) = some src)
    (hd : destination.mapM (normalizeAxis a.ndim) = some dst) {t : Nat} (ht : t < src.length) :
    b.shape[dst[t]'(by
        obtain ⟨src', dst', hs', hd', -, -, hl⟩ := (isSome_moveaxes? a source destination).1
          (by rw [h]; rfl)
        rw [hs] at hs'; rw [hd] at hd'; cases hs'; cases hd'; lia)]? = a.shape[src[t]]? := by
  obtain ⟨src', dst', hs', hd', hv⟩ := (isSome_moveaxes? a source destination).1 (by rw [h]; rfl)
  rw [hs] at hs'; rw [hd] at hd'; cases hs'; cases hd'
  rw [moveaxes?_eq_permuteDims hs hd hv, Option.some.injEq] at h
  subst h
  have hsn := lt_of_mem_of_mapM_normalizeAxis hs
  have hdn := lt_of_mem_of_mapM_normalizeAxis hd
  have hp := isPermutation_moveaxesPerm hv.1 hv.2.1 hv.2.2 hsn hdn
  have hg := getElem?_moveaxesPerm hv.1 hv.2.1 hv.2.2 hsn hdn ht
  have hk : dst[t]'(by lia) < (moveaxesPerm a.ndim src dst).length := by
    rw [hp.length_eq]; exact hdn _ (List.getElem_mem _)
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hg
  rw [shape_permuteDims, List.getElem?_eq_getElem (by simpa using hk)]
  simp only [permuteShape, List.getElem_map, hg]
  rw [List.getElem?_eq_getElem (by have := hsn _ (List.getElem_mem ht); simpa [ndim] using this)]
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show src[t] < a.shape.length from hsn _ (List.getElem_mem ht))]

/-- The entry at `j` of a successful `moveaxes?` is the entry of `a` at the source multi-index of
`permuteDims` with `moveaxesPerm`, whose coordinate `src[t]` is `j[dst[t]]`
(`getElem?_permuteSource_moveaxesPerm`) and whose other coordinates are those of `j` at the
positions not in `dst`, in order. -/
theorem getElem_of_moveaxes?_eq_some {a b : NDArray α} {source destination : List Int}
    {src dst : List Nat} (h : a.moveaxes? source destination = some b)
    (hs : source.mapM (normalizeAxis a.ndim) = some src)
    (hd : destination.mapM (normalizeAxis a.ndim) = some dst) (j : List Nat)
    (hj : InBounds j b.shape) :
    b[j] = a[permuteSource (moveaxesPerm a.ndim src dst) a.ndim j]'(by
      obtain ⟨src', dst', hs', hd', hv⟩ := (isSome_moveaxes? a source destination).1
        (by rw [h]; rfl)
      rw [hs] at hs'; rw [hd] at hd'; cases hs'; cases hd'
      rw [moveaxes?_eq_permuteDims hs hd hv, Option.some.injEq] at h
      subst h
      rw [shape_permuteDims] at hj
      exact inBounds_permuteSource (isPermutation_moveaxesPerm hv.1 hv.2.1 hv.2.2
        (lt_of_mem_of_mapM_normalizeAxis hs) (lt_of_mem_of_mapM_normalizeAxis hd)) hj) := by
  obtain ⟨src', dst', hs', hd', hv⟩ := (isSome_moveaxes? a source destination).1 (by rw [h]; rfl)
  rw [hs] at hs'; rw [hd] at hd'; cases hs'; cases hd'
  rw [moveaxes?_eq_permuteDims hs hd hv, Option.some.injEq] at h
  subst h
  exact getElem_permuteDims ..

end NDArray

end Numeric
