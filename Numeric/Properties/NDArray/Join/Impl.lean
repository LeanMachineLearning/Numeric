/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join.Impl
import all Numeric.NDArray.Join.Impl
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Properties of `Numeric.NDArray.Join.Impl`

The entries of the code of the joins and rearrangements, which the `@[csimp]` theorems of
`Numeric.NDArray.Join` use: the `getElem_*Impl` theorems, and those of the kernels `rollAxis` and
`rollFrom`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem rowEntry_congr {P p : Nat} (hp : p < P) (srcs : List (Storage.RowSrc α P)) {r r' : Nat}
    (hr : r < (srcs.map (·.len)).sum) (hr' : r' < (srcs.map (·.len)).sum) (e : r = r') :
    Storage.rowEntry p hp srcs r hr = Storage.rowEntry p hp srcs r' hr' := by
  subst e; rfl

theorem rowEntry_rowSrcs_concat {P B axis p : Nat} (hp : p < P) {b : Nat} (hb : b < B) :
    ∀ (as : List (NDArray α)) (hle : ∀ a ∈ as, P * (a.shape.getD axis 0 * B) ≤ a.shape.size)
      (i c x : Nat) (_ : locate (concatLengths (shapes as) axis) i = (c, x)) (hc : c < as.length)
      (hx : x < (as[c]'hc).shape.getD axis 0)
      (hr : i * B + b < ((rowSrcs P (fun a => a.shape.getD axis 0 * B) as hle).map (·.len)).sum),
      Storage.rowEntry p hp (rowSrcs P (fun a => a.shape.getD axis 0 * B) as hle) (i * B + b) hr =
        (as[c]'hc).toArray[p * ((as[c]'hc).shape.getD axis 0 * B) + (x * B + b)]'(by
          rw [size_toArray]
          exact Nat.mul_mul_add_mul_add_lt_of_mul_mul_le hp (hle _ (List.getElem_mem hc)) hx hb)
  | [], _, _, _, _, _, hc, _, _ => by simp at hc
  | a :: as, hle, i, c, x, hloc, hc, hx, hr => by
    have hloc' : locate (a.shape.getD axis 0 :: concatLengths (shapes as) axis) i = (c, x) := hloc
    by_cases hi : i < a.shape.getD axis 0
    · simp only [locate, hi, ↓reduceIte, Prod.mk.injEq] at hloc'
      obtain ⟨rfl, rfl⟩ := hloc'
      have hlt : i * B + b < a.shape.getD axis 0 * B := by
        have := Nat.mul_add_le_mul_of_lt (n := B) hi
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
          have := Nat.mul_add_add_le_of_mul_le (o := b) (len := 1) (hle _ (List.getElem_mem hc)) hp (by lia)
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

theorem shape_concatImpl (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    (concatImpl as axis h).shape = concatShape (shapes as) axis := by
  rfl

theorem getElem_concatImpl (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis)
    (j : List Nat) (hj : InBounds j (concatImpl as axis h).shape) :
    (concatImpl as axis h)[j] =
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h
        (by rwa [shape_concatImpl] at hj)))[
        j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h
          (by rwa [shape_concatImpl] at hj)) := by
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
  have hout : flatIndex (concatImpl as axis h).shape j =
      flatIndex (((shapes as).headD []).take axis) (j.take axis) *
        ((rowSrcs _ (fun a => a.shape.getD axis 0 *
          Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum +
        (j.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)) +
          flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1))) := by
    rw [hL, shape_concatImpl, concatShape]
    conv => lhs; rw [← List.set_getElem_self (as := j) (by lia : axis < j.length)]
    rw [flatIndex_set_set hax hjl, ← List.getElem_eq_getD (h := by lia) 0, Nat.add_assoc]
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
    have := Nat.mul_add_le_mul_of_lt (n := Shape.size (((shapes as).headD []).drop (axis + 1))) hjax
    have := flatIndex_lt hb
    lia
  exact (Storage.getElem_toArray_concatRows _ _ (flatIndex_lt hp) hr _).trans
    (rowEntry_rowSrcs_concat (flatIndex_lt hp) (flatIndex_lt hb) as _ _ _ _ rfl hc
      (by have := hx; simpa [concatLengths, List.getD_eq_getElem?_getD] using this) hr)

theorem shape_stackImpl (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) :
    (stackImpl as s hs axis hax).shape = s.insertIdx axis as.length := by
  rfl

theorem getElem_stackImpl (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) (j : List Nat)
    (hj : InBounds j (stackImpl as s hs axis hax).shape) :
    (stackImpl as s hs axis hax)[j] =
      (as[j.getD axis 0]'(stack_getD_lt hax (by rwa [shape_stackImpl] at hj)))[j.eraseIdx axis]'(by
        rw [hs _ (List.getElem_mem _)]
        exact stack_inBounds (by rwa [shape_stackImpl] at hj)) := by
  have hj' : InBounds j (s.insertIdx axis as.length) := hj
  have hjl : j.length = s.length + 1 := by
    rw [hj'.length_eq, List.length_insertIdx_of_le_length hax]
  have hc : j.getD axis 0 < as.length := stack_getD_lt hax hj'
  rw [List.insertIdx_eq_take_append_cons_drop hax] at hj'
  have hsplit : j = j.take axis ++ j.getD axis 0 :: j.drop (axis + 1) := by
    rw [← List.getElem_eq_getD (h := by lia) 0, List.take_append_getElem_cons_drop]
  have hj'' := hj'
  rw [hsplit] at hj''
  have hlen : (j.take axis).length = (s.take axis).length := by simp; lia
  have hp := hj''.append_left hlen
  have hb := (hj''.append_right hlen).2
  have hout : flatIndex (stackImpl as s hs axis hax).shape j =
      flatIndex (s.take axis) (j.take axis) *
        ((rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis)).map (·.len)).sum +
        (j.getD axis 0 * Shape.size (s.drop axis) + flatIndex (s.drop axis) (j.drop (axis + 1))) := by
    rw [map_len_rowSrcs, sum_map_const, shape_stackImpl, List.insertIdx_eq_take_append_cons_drop hax]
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
    have := Nat.mul_add_le_mul_of_lt (n := Shape.size (s.drop axis)) hc
    have := flatIndex_lt hb
    lia
  exact (Storage.getElem_toArray_concatRows _ _ (flatIndex_lt hp) hr _).trans
    (rowEntry_rowSrcs_stack (flatIndex_lt hp) (flatIndex_lt hb) as _ _ hc hr)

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
    rw [e1, List.zipWith_mod_replicate_one, hjk]
  rw [e, List.drop_left' (by simp), flatIndex_append (by simp), flatIndex_replicate_zero]
  simp

namespace NDArray

variable {α : Type u} [Storage α]

theorem shape_tileImpl (a : NDArray α) (reps : List Nat) :
    (a.tileImpl reps).shape = tileShape a.shape reps := by
  rfl

theorem getElem_tileImpl (a : NDArray α) (reps : List Nat) (j : List Nat)
    (hj : InBounds j (a.tileImpl reps).shape) :
    (a.tileImpl reps)[j] = a[tileSource a.shape reps j]'(inBounds_tileSource
      (by rwa [shape_tileImpl] at hj)) := by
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

theorem shape_repeatByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) :
    (a.repeatByImpl k hk tab htab).shape = a.shape.set k tab.size := by
  rfl

theorem getElem_repeatByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) (j : List Nat)
    (hj : InBounds j (a.repeatByImpl k hk tab htab).shape) :
    (a.repeatByImpl k hk tab htab)[j] = a[j.set k (tab.getD (j.getD k 0) 0)]'(
      repeatBy_inBounds hk htab (by rwa [shape_repeatByImpl] at hj)) := by
  have hj' : InBounds j (a.shape.set k tab.size) := by rwa [shape_repeatByImpl] at hj
  have hl : k < j.length := by rw [hj'.length_eq, List.length_set]; exact hk
  have hlt : j.getD k 0 < tab.size := by
    have := hj'.getD_lt (k := k) (by simpa using hk)
    simpa using this
  simp only [repeatByImpl, getElem_gatherAxis]
  refine getElem_congr ?_ _
  conv => rhs; rw [List.set_eq_take_append_cons_drop, ← Array.getElem_eq_getD (h := hlt) 0]
  simp only [hl, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
    flatIndex_take_one_drop hl, ← List.getElem_eq_getD (h := hl) 0]

theorem shape_repeatImpl (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) :
    (a.repeatImpl axis repeats h).shape = a.shape.set axis repeats.sum := by
  unfold repeatImpl
  split
  · simp [shape_repeatByImpl, size_repeatTable]
  · rename_i hk
    rw [List.set_eq_of_length_le (by lia)]

theorem getElem_repeatImpl (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) (j : List Nat)
    (hj : InBounds j (a.repeatImpl axis repeats h).shape) :
    (a.repeatImpl axis repeats h)[j] = a[j.set axis (locate repeats (j.getD axis 0)).1]'(
      repeat_inBounds h (by rwa [shape_repeatImpl] at hj)) := by
  have hj' : InBounds j (a.shape.set axis repeats.sum) := by rwa [shape_repeatImpl] at hj
  by_cases hk : axis < a.shape.length
  · have e : a.repeatImpl axis repeats h = a.repeatByImpl axis hk (repeatTable repeats 0 #[])
        (repeatTable_lt h hk) := by
      unfold repeatImpl; simp only [hk, ↓reduceDIte]
    have hlt : j.getD axis 0 < (repeatTable repeats 0 #[]).size := by
      have := hj'.getD_lt (k := axis) (by simpa using hk)
      simpa [size_repeatTable] using this
    rw [getElem_of_eq e, getElem_repeatByImpl]
    refine getElem_congr ?_ _
    rw [← Array.getElem_eq_getD (h := hlt) 0, getElem_repeatTable]
    simp
  · have e : a.repeatImpl axis repeats h = a := by
      unfold repeatImpl; simp only [hk, ↓reduceDIte]
    rw [getElem_of_eq e]
    refine getElem_congr ?_ _
    rw [List.set_eq_of_length_le]
    rw [hj'.length_eq, List.length_set]
    lia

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

theorem shape_rollSlabsImpl (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L) :
    (a.rollSlabsImpl P L s h hs).shape = a.shape := by
  rfl

theorem getElem_rollSlabsImpl (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L)
    (j : List Nat) (hj : InBounds j (a.rollSlabsImpl P L s h hs).shape) :
    (a.rollSlabsImpl P L s h hs)[j] = a.toArray[flatIndex a.shape j / L * L +
      rollNat s L (flatIndex a.shape j % L)]'(by
        rw [size_toArray]
        exact rollSlabs_pos_lt h hs (flatIndex_lt (by rwa [shape_rollSlabsImpl] at hj))) := by
  rw [getElem_eq_toArray]
  simp only [toArray, rollSlabsImpl, Storage.toArray_rollRows, Array.getElem_ofFn]

theorem shape_rollAxisByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) : (a.rollAxisByImpl k hk n s hn hs).shape = a.shape := by
  rfl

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

theorem getElem_rollAxisByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) (j : List Nat)
    (hj : InBounds j (a.rollAxisByImpl k hk n s hn hs).shape) :
    (a.rollAxisByImpl k hk n s hn hs)[j] = a[j.set k (rollNat s n (j.getD k 0))]'(
      rollAxisBy_inBounds hk hn hs (by rwa [shape_rollAxisByImpl] at hj)) := by
  have hj' : InBounds j a.shape := by rwa [shape_rollAxisByImpl] at hj
  have hl : k < j.length := by rw [hj'.length_eq]; exact hk
  have hjk : j[k] < a.shape[k] := hj'.getElem_lt k hl
  subst hn
  have hj2 : InBounds j (a.shape.set k a.shape[k]) := by rw [List.set_getElem_self]; exact hj'
  have hb := hj2.take_drop_of_set hk
  have hB := flatIndex_lt hb.2
  have hsplit := flatIndex_eq_set hk hj'.length_eq
  simp only [rollAxisByImpl]
  rw [getElem_rollSlabsImpl, getElem_eq_toArray]
  congr 1
  have hr : j[k] * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1)) <
      a.shape[k] * Shape.size (a.shape.drop (k + 1)) := by
    have := Nat.mul_add_le_mul_of_lt (n := Shape.size (a.shape.drop (k + 1))) hjk
    lia
  have e1 : flatIndex a.shape j =
      flatIndex (a.shape.take k) (j.take k) * (a.shape[k] * Shape.size (a.shape.drop (k + 1))) +
        (j[k] * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))) := by
    rw [hsplit, Nat.add_assoc]
  rw [e1, Nat.mul_add_div_of_lt hr, Nat.mul_add_mod_of_lt hr, rollNat_mul (Nat.le_of_lt hs) hB,
    ← List.getElem_eq_getD (h := hl) 0]
  generalize rollNat s a.shape[k] j[k] = x
  conv => rhs; rw [← List.set_getElem_self (as := a.shape) hk]
  rw [flatIndex_set_set hk hj'.length_eq, Nat.add_assoc]

@[simp] theorem shape_rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) :
    (a.rollAxis k hk t).shape = a.shape := by
  unfold rollAxis
  dsimp only
  split <;> rfl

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
  · have e : a.rollAxis k hk t = a.rollAxisByImpl k hk (a.shape[k]'hk) (rollShift (a.shape[k]'hk) t)
        rfl (rollShift_lt h0.1 t) := by
      unfold rollAxis; simp only [h0, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_rollAxisByImpl]
    exact getElem_congr (by rw [← List.getElem_eq_getD (h := hl) 0]) _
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

theorem shape_rollFlatImpl (a : NDArray α) (t : Int) : (a.rollFlatImpl t).shape = a.shape := by
  unfold rollFlatImpl
  dsimp only
  split <;> rfl

theorem getElem_rollFlatImpl (a : NDArray α) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollFlatImpl t).shape) :
    (a.rollFlatImpl t)[j] = a[rollFlatIndex a.shape t j]'(inBounds_rollFlatIndex (s := a.shape)
      (t := t) (by rwa [shape_rollFlatImpl] at hj)) := by
  have hj' : InBounds j a.shape := by rwa [shape_rollFlatImpl] at hj
  have hk := flatIndex_lt hj'
  have hn : 0 < a.shape.size := by lia
  have e : a.rollFlatImpl t = a.rollFlatBy a.shape.size (rollShift a.shape.size t) rfl
      (rollShift_lt hn t) := by
    unfold rollFlatImpl; simp only [hn, ↓reduceDIte]
  rw [getElem_of_eq e]
  simp only [rollFlatBy]
  rw [getElem_rollSlabsImpl, getElem_eq_toArray]
  congr 1
  rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, rollFlatIndex,
    flatIndex_unflattenIndex (Int.toNat_sub_emod_lt t hk), rollNat_rollShift t hk]
  simp

end NDArray

end Numeric
