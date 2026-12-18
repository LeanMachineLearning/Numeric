/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.NDArray.Reduce
public import Numeric.Properties.NDArray.Reduce
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Index maps of the joins and rearrangements

The definitions that the specifications of `Numeric.NDArray.Join` and their code
(`Numeric.NDArray.Join.Impl`) share, with their lemmas: positions in a concatenation (`locate`), the
shapes of concatenations (`ConcatCompat`, `concatShape`), the index maps of `tile`, `flip`, `roll` and
`rollFlat` (`tileSource`, `flipIndex`, `rollIndex`, `rollFlatIndex`), the roll of a position
(`rollNat`), and the bounds of the index maps of the specifications.
-/

@[expose] public section

universe u

namespace Numeric

open Shape

/-! ### Multi-indices -/

theorem InBounds.getD_lt {i : List Nat} {s : Shape} (h : InBounds i s) {k : Nat} (hk : k < s.length) :
    i.getD k 0 < s[k] := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  exact h.getElem_lt k (by lia)

/-- Inserting a coordinate below the length `s[k]` into a multi-index of `s.eraseIdx k` gives a
multi-index of `s`. -/
theorem InBounds.insertIdx_of_eraseIdx : {s : Shape} → {i : List Nat} → {k x : Nat} →
    InBounds i (s.eraseIdx k) → (hk : k < s.length) → x < s[k] → InBounds (i.insertIdx k x) s
  | _ :: _, _, 0, _, h, _, hx => by simpa using ⟨hx, h⟩
  | _ :: _, a :: i, k + 1, _, h, hk, hx => by
    simp only [List.eraseIdx_cons_succ, inBounds_cons_cons] at h
    simpa using ⟨h.1, InBounds.insertIdx_of_eraseIdx h.2 (by simpa using hk) (by simpa using hx)⟩
  | _ :: s, [], k + 1, _, h, _, _ => by simp at h
  | [], _, _, _, _, hk, _ => by simp at hk

theorem InBounds.insertIdx : {i : List Nat} → {s : Shape} → InBounds i s → {k x n : Nat} → x < n →
    k ≤ s.length → InBounds (i.insertIdx k x) (s.insertIdx k n)
  | _, _, h, 0, _, _, hx, _ => by simpa using ⟨hx, h⟩
  | a :: i, m :: s, h, k + 1, _, _, hx, hk => by
    simpa using ⟨h.1, InBounds.insertIdx h.2 hx (by simpa using hk)⟩
  | [], [], _, _ + 1, _, _, _, hk => by simp at hk
  | [], _ :: _, h, _ + 1, _, _, _, _ => h.elim
  | _ :: _, [], h, _ + 1, _, _, _, _ => h.elim

/-- The number of entries of `s` with the length of axis `k` replaced by `n`. -/
theorem size_set_of_lt {s : Shape} {k n : Nat} (hk : k < s.length) :
    size (s.set k n) = size (s.take k) * (n * size (s.drop (k + 1))) := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte]
  rw [size_append, size_cons]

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

/-! ### Locating a position in a concatenation -/

/-- `locate ns i`: position `i` of the concatenation of pieces of lengths `ns` is position
`(locate ns i).2` of the piece `(locate ns i).1` (see `locate_spec`). -/
def locate : List Nat → Nat → Nat × Nat
  | [], i => (0, i)
  | n :: ns, i => if i < n then (0, i) else ((locate ns (i - n)).1 + 1, (locate ns (i - n)).2)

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

theorem locate_fst_lt : {ns : List Nat} → {i : Nat} → i < ns.sum → (locate ns i).1 < ns.length
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    unfold locate
    split
    · simp
    · simp only [List.length_cons, Nat.add_lt_add_iff_right]
      exact locate_fst_lt (by simp at h; lia)

theorem locate_snd_lt : {ns : List Nat} → {i : Nat} → (h : i < ns.sum) →
    (locate ns i).2 < ns[(locate ns i).1]'(locate_fst_lt h)
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    have h' : i - n < ns.sum ∨ i < n := by simp at h; lia
    by_cases hi : i < n
    · simp [locate, hi]
    · simp only [locate, hi, ↓reduceIte, List.getElem_cons_succ]
      exact locate_snd_lt (by lia)

/-! ### Concatenation -/

/-- The shapes `shapes` can be concatenated along `axis`: there is at least one, the first one has
more than `axis` axes, and all of them agree with the first one outside `axis`. -/
def ConcatCompat : List Shape → Nat → Prop
  | [], _ => False
  | s :: rest, axis => axis < s.length ∧ ∀ t ∈ rest, t.set axis 0 = s.set axis 0

instance : (shapes : List Shape) → (axis : Nat) → Decidable (ConcatCompat shapes axis)
  | [], _ => isFalse nofun
  | _ :: _, _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The lengths along `axis` of the shapes `shapes`. -/
def concatLengths (shapes : List Shape) (axis : Nat) : List Nat := shapes.map (·.getD axis 0)

/-- The shape of the concatenation along `axis` of arrays of shapes `shapes`. -/
def concatShape (shapes : List Shape) (axis : Nat) : Shape :=
  (shapes.headD []).set axis (concatLengths shapes axis).sum

@[simp] theorem length_concatLengths (shapes : List Shape) (axis : Nat) :
    (concatLengths shapes axis).length = shapes.length := by
  simp [concatLengths]

theorem ConcatCompat.axis_lt {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis) :
    axis < (shapes.headD []).length := by
  cases shapes with
  | nil => exact h.elim
  | cons s rest => exact h.1

/-- Each shape of a concatenation is the first one with its own length along the axis. -/
theorem ConcatCompat.eq_set {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {t : Shape} (ht : t ∈ shapes) : t = (shapes.headD []).set axis (t.getD axis 0) := by
  cases shapes with
  | nil => exact h.elim
  | cons s rest =>
    simp only [List.headD_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1, Option.getD_some,
        List.set_getElem_self]
    · have he := h.2 t ht
      have hl : t.length = s.length := by
        have := congrArg List.length he
        simpa using this
      have hax : axis < t.length := hl ▸ h.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some]
      calc t = (t.set axis 0).set axis t[axis] := by rw [List.set_set, List.set_getElem_self]
        _ = s.set axis t[axis] := by rw [he, List.set_set]

theorem ConcatCompat.getD_lt {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {j : List Nat} (hj : InBounds j (concatShape shapes axis)) :
    j.getD axis 0 < (concatLengths shapes axis).sum := by
  have hax := h.axis_lt
  have := hj.getD_lt (k := axis) (by simpa [concatShape] using hax)
  simpa [concatShape] using this

theorem ConcatCompat.locate_fst_lt {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {j : List Nat} (hj : InBounds j (concatShape shapes axis)) :
    (locate (concatLengths shapes axis) (j.getD axis 0)).1 < shapes.length := by
  have := Numeric.locate_fst_lt (h.getD_lt hj)
  simpa using this

theorem ConcatCompat.inBounds {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {j : List Nat} (hj : InBounds j (concatShape shapes axis)) :
    InBounds (j.set axis (locate (concatLengths shapes axis) (j.getD axis 0)).2)
      (shapes[(locate (concatLengths shapes axis) (j.getD axis 0)).1]'(h.locate_fst_lt hj)) := by
  rw [h.eq_set (List.getElem_mem (h.locate_fst_lt hj))]
  apply hj.set_set
  have := locate_snd_lt (h.getD_lt hj)
  simpa [concatLengths] using this

namespace NDArray

variable {α : Type u} [Storage α]

/-- The shapes of a list of arrays. -/
abbrev shapes (as : List (NDArray α)) : List Shape := as.map (·.shape)

theorem concat_locate_lt {as : List (NDArray α)} {axis : Nat}
    (h : ConcatCompat (shapes as) axis) {j : List Nat} (hj : InBounds j (concatShape (shapes as) axis)) :
    (locate (concatLengths (shapes as) axis) (j.getD axis 0)).1 < as.length := by
  simpa using h.locate_fst_lt hj

theorem concat_inBounds {as : List (NDArray α)} {axis : Nat}
    (h : ConcatCompat (shapes as) axis) {j : List Nat} (hj : InBounds j (concatShape (shapes as) axis)) :
    InBounds (j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2)
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h hj)).shape := by
  simpa using h.inBounds hj

theorem stack_getD_lt {s : Shape} {axis n : Nat} (hax : axis ≤ s.length) {j : List Nat}
    (hj : InBounds j (s.insertIdx axis n)) : j.getD axis 0 < n := by
  have hl : axis < (s.insertIdx axis n).length := by
    rw [List.length_insertIdx_of_le_length hax]; lia
  have := hj.getD_lt hl
  simpa using this

theorem stack_inBounds {s : Shape} {axis n : Nat} {j : List Nat}
    (hj : InBounds j (s.insertIdx axis n)) : InBounds (j.eraseIdx axis) s := by
  have := hj.eraseIdx axis
  rwa [List.eraseIdx_insertIdx_self] at this

theorem select_inBounds {s : Shape} {axis k : Nat} (hk : k < s.getD axis 0) {j : List Nat}
    (hj : InBounds j (s.eraseIdx axis)) : InBounds (j.insertIdx axis k) s := by
  have hax : axis < s.length := by
    refine Classical.byContradiction fun h => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)] at hk
    simp at hk
  refine hj.insertIdx_of_eraseIdx hax ?_
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax] using hk

theorem select_axis_lt {s : Shape} {axis k : Nat} (hk : k < s.getD axis 0) : axis < s.length := by
  refine Classical.byContradiction fun h => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)] at hk
  simp at hk

theorem select_lt {s : Shape} {axis k : Nat} (hk : k < s.getD axis 0) :
    k < s[axis]'(select_axis_lt hk) := by
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (select_axis_lt hk),
    Option.getD_some] at hk

end NDArray

/-- The shape of `tile`: the shape and the repetitions, padded on the left with `1`s to the same
length, multiplied axis by axis. -/
def tileShape (s : Shape) (reps : List Nat) : Shape :=
  List.zipWith (· * ·) (padLeft s reps.length) (padLeft reps s.length)

/-- The multi-index of the input of `tile` at the multi-index `j` of the result: each coordinate
modulo the length of its axis, without the coordinates of the axes added by the padding. -/
def tileSource (s : Shape) (reps : List Nat) (j : List Nat) : List Nat :=
  (List.zipWith (· % ·) j (padLeft s reps.length)).drop (reps.length - s.length)

theorem inBounds_zipWith_mod : {j : List Nat} → {s t : Shape} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) → InBounds (List.zipWith (· % ·) j s) s
  | [], [], [], _, _ => trivial
  | a :: j, n :: s, m :: t, hl, h => by
    simp only [List.zipWith_cons_cons, inBounds_cons_cons] at h ⊢
    refine ⟨Nat.mod_lt _ ?_, inBounds_zipWith_mod (by simpa using hl) h.2⟩
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at h
  | [], _ :: _, _ :: _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

theorem inBounds_tileSource {s : Shape} {reps : List Nat} {j : List Nat}
    (hj : InBounds j (tileShape s reps)) : InBounds (tileSource s reps j) s := by
  have h := inBounds_zipWith_mod (by simp; lia) hj
  have := h.drop (reps.length - s.length)
  simpa [padLeft, tileSource] using this

theorem repeat_inBounds {s : Shape} {axis : Nat} {repeats : List Nat}
    (h : repeats.length = s.getD axis 0) {j : List Nat} (hj : InBounds j (s.set axis repeats.sum)) :
    InBounds (j.set axis (locate repeats (j.getD axis 0)).1) s := by
  by_cases hax : axis < s.length
  · have hlt : j.getD axis 0 < repeats.sum := by
      have := hj.getD_lt (k := axis) (by simpa using hax)
      simpa using this
    have := hj.set_set (n := s[axis]) (x := (locate repeats (j.getD axis 0)).1)
      (by have := locate_fst_lt hlt; rw [h] at this; simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hax] using this)
    rwa [List.set_getElem_self] at this
  · have h1 : s.set axis repeats.sum = s := List.set_eq_of_length_le (by lia)
    rw [h1] at hj
    rwa [List.set_eq_of_length_le (by rw [hj.length_eq]; lia)]

namespace NDArray

variable {α : Type u} [Storage α]

theorem repeatBy_inBounds {s : Shape} {k : Nat} (hk : k < s.length) {tab : Array Nat}
    (htab : ∀ i (hi : i < tab.size), tab[i] < s[k]) {j : List Nat}
    (hj : InBounds j (s.set k tab.size)) : InBounds (j.set k (tab.getD (j.getD k 0) 0)) s := by
  have hlt : j.getD k 0 < tab.size := by
    have := hj.getD_lt (k := k) (by simpa using hk)
    simpa using this
  have := hj.set_set (n := s[k]) (x := tab.getD (j.getD k 0) 0) (by
    rw [← Array.getElem_eq_getD (h := hlt) 0]; exact htab _ hlt)
  rwa [List.set_getElem_self] at this

end NDArray

/-- The multi-index of the input of `flip` at the multi-index `i` of the result: the coordinates
along the axes where the mask is `true` are reversed. -/
def flipIndex : List Bool → Shape → List Nat → List Nat
  | b :: m, n :: s, i :: is => (if b then n - 1 - i else i) :: flipIndex m s is
  | _, _, is => is

theorem inBounds_flipIndex : {m : List Bool} → {s : Shape} → {i : List Nat} → InBounds i s →
    InBounds (flipIndex m s i) s
  | b :: m, n :: s, i :: is, h => by
    refine ⟨?_, inBounds_flipIndex h.2⟩
    have := h.1
    split <;> lia
  | [], _, _, h => h
  | _ :: _, [], [], h => h
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

/-- The multi-index of the input of `roll` at the multi-index `i` of the result: along axis `k`, the
coordinate is shifted back by `shifts[k]`, modulo the length of the axis. Missing shifts are `0`. -/
def rollIndex : List Int → Shape → List Nat → List Nat
  | t :: ts, n :: s, i :: is => (((i : Int) - t) % (n : Int)).toNat :: rollIndex ts s is
  | _, _, is => is

theorem inBounds_rollIndex : {ts : List Int} → {s : Shape} → {i : List Nat} → InBounds i s →
    InBounds (rollIndex ts s i) s
  | t :: _, _ :: _, _ :: _, h => ⟨Int.toNat_sub_emod_lt t h.1, inBounds_rollIndex h.2⟩
  | [], _, _, h => h
  | _ :: _, [], [], h => h
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

/-- The source position `(i - s) mod n` of the position `i < n` of a roll by `s < n`, computed with
natural numbers. -/
@[inline] def rollNat (s n i : Nat) : Nat := if i < s then i + (n - s) else i - s

theorem rollNat_lt {s n i : Nat} (hs : s < n) (hi : i < n) : rollNat s n i < n := by
  unfold rollNat
  split <;> lia

/-- The multi-index of the input of `rollFlat` at the multi-index `i` of the result: the position in
row-major order is shifted back by `t`, modulo the number of entries. -/
def rollFlatIndex (s : Shape) (t : Int) (i : List Nat) : List Nat :=
  unflattenIndex s (((flatIndex s i : Int) - t) % (s.size : Int)).toNat

theorem inBounds_rollFlatIndex {s : Shape} {t : Int} {i : List Nat} (h : InBounds i s) :
    InBounds (rollFlatIndex s t i) s :=
  inBounds_unflattenIndex (Int.toNat_sub_emod_lt t (flatIndex_lt h))

namespace NDArray

variable {α : Type u} [Storage α]

theorem rollSlabs_pos_lt {P L s n k : Nat} (h : P * L = n) (hs : s ≤ L) (hk : k < n) :
    k / L * L + rollNat s L (k % L) < n := by
  have hk' : k < P * L := by rw [h]; exact hk
  have := Nat.mul_add_add_le_of_mul_le (o := rollNat s L (k % L)) (len := 1) (Nat.le_refl (P * L))
    (Nat.div_lt_of_lt_mul' hk') (by
      have := Nat.mod_lt_of_lt_mul hk'
      unfold rollNat; split <;> lia)
  lia

theorem rollAxisBy_inBounds {s : Shape} {k : Nat} (hk : k < s.length) {n t : Nat}
    (hn : n = s[k]) (ht : t < n) {j : List Nat} (hj : InBounds j s) :
    InBounds (j.set k (rollNat t n (j.getD k 0))) s := by
  have := hj.set (k := k) (x := rollNat t n (j.getD k 0)) (n := s[k]) (by
    rw [← hn]; exact rollNat_lt ht (by have := hj.getD_lt hk; lia))
  rwa [List.set_getElem_self] at this

end NDArray

end Numeric
