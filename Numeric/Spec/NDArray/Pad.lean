/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Pad
public import Numeric.Spec.NDArray.AdvancedIndex
import all Numeric.NDArray.Pad
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Index

/-!
# Properties of `Numeric.NDArray.Pad`

* `getElem_padFrom`: in the modes other than `constant`, the entry of the padded array at `j` is the
  entry of `a` at `padSourceIdx`: coordinate `i` of an axis of length `n > 0` padded by `(b, e)` comes
  from coordinate `padSource mode n (i - b)`.
* `getElem_padConstant`: in the mode `constant`, the entry at `j` is the entry of `a` at `j - b` if
  `j` lies in the slices `[b, b + n)`, and the value otherwise.
-/

public section

universe u

namespace Numeric

open Shape

/-- The multi-index of `a` of the multi-index `i` of `a` padded by `widths` in a mode other than
`constant`. Axes of length `0` are not padded. -/
@[expose] def padSourceIdx (mode : PadMode) : Shape → List (Nat × Nat) → List Nat → List Nat
  | n :: s, w :: ws, i :: is =>
    (if n = 0 then i else padSource mode n ((i : Int) - w.1)) :: padSourceIdx mode s ws is
  | _, _, is => is

/-- The shape of `padFrom`: axes of length `0` are not padded. -/
@[expose] def padFromShape : Shape → List (Nat × Nat) → Shape
  | n :: s, w :: ws => (if n = 0 then 0 else w.1 + n + w.2) :: padFromShape s ws
  | s, _ => s

theorem padFromShape_eq_padShape : {s : Shape} → {ws : List (Nat × Nat)} → s.length = ws.length →
    (∀ p ∈ s.zip ws, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0)) → padFromShape s ws = padShape s ws
  | [], [], _, _ => rfl
  | n :: s, w :: ws, hl, h => by
    have hw := h (n, w) List.mem_cons_self
    have ih := padFromShape_eq_padShape (s := s) (ws := ws) (by simpa using hl)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [padShape] at ih
    simp only [padFromShape, padShape, List.zip_cons_cons, List.map_cons, ih]
    congr 1
    split <;> simp_all

@[simp] theorem shape_padIndices (mode : PadMode) (n b e : Nat) :
    (padIndices mode n b e).shape = [b + n + e] := by
  rfl

theorem getElem_padIndices (mode : PadMode) (n b e k : Nat)
    (hk : InBounds [k] (padIndices mode n b e).shape) :
    (padIndices mode n b e)[[k]] = ((padSource mode n ((k : Int) - b) : Nat) : Int) := by
  have hk' : k < b + n + e := by simpa [InBounds] using hk
  rw [NDArray.getElem_eq_toArray]
  simp [padIndices, NDArray.toArray_ofArray, flatIndex]

namespace NDArray

variable {α : Type u} [Storage α]

theorem take_pad_index {d : Nat} {j : List Nat} (hj : d < j.length) :
    j = j.take d ++ j.getD d 0 :: j.drop (d + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    ← List.drop_eq_getElem_cons hj, List.take_append_drop]

theorem take_pad_drop {d : Nat} {j : List Nat} (hj : d < j.length) :
    j.drop d = j.getD d 0 :: j.drop (d + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.drop_eq_getElem_cons hj

theorem take_pad_take {d : Nat} {j : List Nat} (hj : d < j.length) :
    j.take (d + 1) = j.take d ++ [j.getD d 0] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.take_succ_eq_append_getElem hj

theorem take_succ_append_cons : ∀ {L R : List Nat} {x d : Nat}, L.length = d →
    (L ++ x :: R).take (d + 1) = L ++ [x]
  | [], _, _, _, h => by subst h; rfl
  | y :: L, R, x, d, h => by
    subst h
    rw [List.cons_append, List.length_cons, List.take_succ_cons,
      take_succ_append_cons (L := L) (R := R) rfl]
    rfl

theorem drop_succ_append_cons : ∀ {L R : List Nat} {x d : Nat}, L.length = d →
    (L ++ x :: R).drop (d + 1) = R
  | [], _, _, _, h => by subst h; rfl
  | y :: L, R, x, d, h => by
    subst h
    rw [List.cons_append, List.length_cons, List.drop_succ_cons,
      drop_succ_append_cons (L := L) (R := R) rfl]

theorem getD_append_cons {L R : List Nat} {x d : Nat} (h : L.length = d) :
    (L ++ x :: R).getD d 0 = x := by
  subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem take_succ_append_parts {j R : List Nat} {d : Nat} (hj : d < j.length) :
    (j.take (d + 1) ++ R).take d = j.take d ∧ (j.take (d + 1) ++ R).getD d 0 = j.getD d 0 ∧
      (j.take (d + 1) ++ R).drop (d + 1) = R := by
  rw [take_pad_take hj, List.append_assoc, List.singleton_append]
  have hl : (j.take d).length = d := by simp; lia
  refine ⟨?_, getD_append_cons hl, drop_succ_append_cons hl⟩
  rw [List.take_append_of_le_length (by lia), List.take_of_length_le (by lia)]

theorem shape_take_padIndices (mode : PadMode) (a : NDArray α) {d : Nat} (hd : d < a.ndim)
    (hn : 0 < a.shape.getD d 0) (b e : Nat) :
    (a.take (padIndices mode (a.shape.getD d 0) b e) d hd (padIndices_valid mode hn b e)).shape =
      a.shape.take d ++ (b + a.shape.getD d 0 + e) :: a.shape.drop (d + 1) := by
  rw [shape_take, takeShape, shape_padIndices]
  rfl

/-- One axis of `pad`: the coordinate `i` along `d` comes from `padSource mode n (i - b)`. -/
theorem getElem_take_padIndices (mode : PadMode) (a : NDArray α) {d : Nat} (hd : d < a.ndim)
    (hn : 0 < a.shape.getD d 0) (b e : Nat) (j : List Nat)
    (hj : InBounds j (a.take (padIndices mode (a.shape.getD d 0) b e) d hd
      (padIndices_valid mode hn b e)).shape) :
    ∃ h, (a.take (padIndices mode (a.shape.getD d 0) b e) d hd (padIndices_valid mode hn b e))[j] =
      a[j.take d ++ padSource mode (a.shape.getD d 0) ((j.getD d 0 : Int) - b) ::
        j.drop (d + 1)]'h := by
  have hj' := hj
  rw [shape_take_padIndices mode a hd hn] at hj'
  have hl := hj'.length_eq
  have hd' : d < a.shape.length := hd
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at hl
  have hjd : d < j.length := by lia
  have hx : (j.drop d).take (padIndices mode (a.shape.getD d 0) b e).ndim = [j.getD d 0] := by
    have : (padIndices mode (a.shape.getD d 0) b e).ndim = 1 := by simp [ndim]
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjd, Option.getD_some,
      List.drop_eq_getElem_cons hjd]
    rfl
  have hnd : (padIndices mode (a.shape.getD d 0) b e).ndim = 1 := by simp [ndim]
  rw [getElem_take]
  have hv : ∀ (x : List Nat) (hx' : InBounds x (padIndices mode (a.shape.getD d 0) b e).shape),
      x = [j.getD d 0] → (padIndices mode (a.shape.getD d 0) b e)[x] =
        ((padSource mode (a.shape.getD d 0) ((j.getD d 0 : Int) - b) : Nat) : Int) := by
    intro x hx' hxe
    subst hxe
    exact getElem_padIndices ..
  have heq : j.take d ++ wrapIndex (a.shape.getD d 0)
      ((padIndices mode (a.shape.getD d 0) b e)[(j.drop d).take
        (padIndices mode (a.shape.getD d 0) b e).ndim]'(takeShape_parts hd (by simpa using hj)).2.1) ::
      j.drop (d + (padIndices mode (a.shape.getD d 0) b e).ndim) =
      j.take d ++ padSource mode (a.shape.getD d 0) ((j.getD d 0 : Int) - b) :: j.drop (d + 1) := by
    have hx1 : (j.drop d).take 1 = [j.getD d 0] := by rw [← hnd]; exact hx
    simp only [hnd]
    rw [hv _ _ hx1]
    simp only [wrapIndex]
    congr 2
  exact ⟨heq ▸ take_inBounds hd (padIndices_valid mode hn b e) (by simpa using hj)
    (takeShape_parts hd (by simpa using hj)).2.1, getElem_congr heq _⟩

/-- The padding of the axes from `d` on: its shape and entries. -/
theorem padFrom_spec (mode : PadMode) :
    ∀ (ws : List (Nat × Nat)) (d : Nat) (a : NDArray α), d + ws.length = a.ndim →
      (padFrom mode d a ws).shape = a.shape.take d ++ padFromShape (a.shape.drop d) ws ∧
      ∀ (j : List Nat) (hj : InBounds j (padFrom mode d a ws).shape),
        ∃ h, (padFrom mode d a ws)[j] =
          a[j.take d ++ padSourceIdx mode (a.shape.drop d) ws (j.drop d)]'h
  | [], d, a, hlen => by
    have hd : a.shape.length = d := by simpa [ndim] using hlen.symm
    have hdrop : a.shape.drop d = [] := List.drop_eq_nil_of_le (by lia)
    refine ⟨?_, fun j hj => ?_⟩
    · simp [padFrom, hdrop, padFromShape, List.take_of_length_le (show a.shape.length ≤ d by lia)]
    · have hjl : j.length = d := by
        have := hj.length_eq; simp [padFrom] at this; lia
      have e : j.take d ++ padSourceIdx mode (a.shape.drop d) [] (j.drop d) = j := by
        rw [hdrop]
        simp only [padSourceIdx]
        exact List.take_append_drop d j
      exact ⟨by rw [e]; simpa [padFrom] using hj, getElem_congr e.symm _⟩
  | w :: ws, d, a, hlen => by
    have hd : d < a.ndim := by simp at hlen; lia
    have hd' : d < a.shape.length := hd
    have hdrop : a.shape.drop d = a.shape.getD d 0 :: a.shape.drop (d + 1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd', Option.getD_some]
      exact List.drop_eq_getElem_cons hd'
    have htake : a.shape.take (d + 1) = a.shape.take d ++ [a.shape.getD d 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd', Option.getD_some]
      exact List.take_succ_eq_append_getElem hd'
    by_cases hn : 0 < a.shape.getD d 0
    · have hP : padFrom mode d a (w :: ws) = padFrom mode (d + 1)
          (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
            (padIndices_valid mode hn _ _)) ws := by
        simp only [padFrom, hd, hn, and_self, ↓reduceDIte]
      have ht := shape_take_padIndices mode a hd hn w.1 w.2
      have htn : (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
          (padIndices_valid mode hn _ _)).ndim = a.ndim := by
        simp only [ndim, ht, List.length_append, List.length_take, List.length_cons,
          List.length_drop]
        lia
      obtain ⟨ihs, ihg⟩ := padFrom_spec mode ws (d + 1) _ (by rw [htn]; simp at hlen; lia)
      have httake : (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
          (padIndices_valid mode hn _ _)).shape.take (d + 1) =
          a.shape.take d ++ [w.1 + a.shape.getD d 0 + w.2] := by
        rw [ht, take_succ_append_cons (by simp; lia)]
      have htdrop : (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
          (padIndices_valid mode hn _ _)).shape.drop (d + 1) = a.shape.drop (d + 1) := by
        rw [ht, drop_succ_append_cons (by simp; lia)]
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hP, ihs, httake, htdrop, hdrop]
        simp only [padFromShape, Nat.pos_iff_ne_zero.1 hn, ↓reduceIte, List.append_assoc,
          List.singleton_append]
      · have hjl : d < j.length := by
          have := (hP ▸ hj).length_eq
          rw [ihs, httake, htdrop] at this
          simp at this; lia
        obtain ⟨h1, e1⟩ := ihg j (hP ▸ hj)
        obtain ⟨h2, e2⟩ := getElem_take_padIndices mode a hd hn w.1 w.2 _ h1
        have hidx : (j.take (d + 1) ++ padSourceIdx mode ((a.take (padIndices mode (a.shape.getD d 0)
            w.1 w.2) d hd (padIndices_valid mode hn _ _)).shape.drop (d + 1)) ws (j.drop (d + 1))).take d ++
            padSource mode (a.shape.getD d 0) (((j.take (d + 1) ++ padSourceIdx mode
              ((a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
                (padIndices_valid mode hn _ _)).shape.drop (d + 1)) ws (j.drop (d + 1))).getD d 0 : Nat) -
              (w.1 : Int)) ::
            (j.take (d + 1) ++ padSourceIdx mode ((a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
              (padIndices_valid mode hn _ _)).shape.drop (d + 1)) ws (j.drop (d + 1))).drop (d + 1) =
            j.take d ++ padSourceIdx mode (a.shape.drop d) (w :: ws) (j.drop d) := by
          obtain ⟨p1, p2, p3⟩ := take_succ_append_parts (R := padSourceIdx mode
            ((a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
              (padIndices_valid mode hn _ _)).shape.drop (d + 1)) ws (j.drop (d + 1))) hjl
          rw [p1, p2, p3, htdrop, hdrop, take_pad_drop hjl]
          simp only [padSourceIdx, Nat.pos_iff_ne_zero.1 hn, ↓reduceIte]
        exact ⟨hidx ▸ h2, by rw [getElem_of_eq hP, e1, e2]; exact getElem_congr hidx _⟩
    · have hn0 : a.shape.getD d 0 = 0 := by lia
      have hP : padFrom mode d a (w :: ws) = padFrom mode (d + 1) a ws := by
        simp only [padFrom, hn, and_false, ↓reduceDIte]
      obtain ⟨ihs, ihg⟩ := padFrom_spec mode ws (d + 1) a (by simp at hlen; lia)
      refine ⟨?_, fun j hj => ?_⟩
      · rw [hP, ihs, htake, hdrop]
        simp only [padFromShape, hn0, ↓reduceIte, List.append_assoc, List.singleton_append]
      · have hjl : d < j.length := by
          have := (hP ▸ hj).length_eq
          rw [ihs, htake] at this
          simp at this; lia
        obtain ⟨h1, e1⟩ := ihg j (hP ▸ hj)
        have hidx : j.take (d + 1) ++ padSourceIdx mode (a.shape.drop (d + 1)) ws (j.drop (d + 1)) =
            j.take d ++ padSourceIdx mode (a.shape.drop d) (w :: ws) (j.drop d) := by
          rw [hdrop, take_pad_drop hjl, take_pad_take hjl]
          simp only [padSourceIdx, hn0, ↓reduceIte, List.append_assoc, List.singleton_append]
        exact ⟨hidx ▸ h1, by rw [getElem_of_eq hP, e1]; exact getElem_congr hidx _⟩

/-- `pad` in a mode other than `constant`: the shape `padShape`, and the entry at `j` is the entry
of `a` at `padSourceIdx`. -/
theorem pad?_spec (a : NDArray α) {widths : List (Nat × Nat)} {mode : PadMode} (x : α)
    (hm : mode ≠ .constant) (hw : a.ndim = widths.length)
    (hz : ∀ p ∈ a.shape.zip widths, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0)) :
    ∃ r, a.pad? widths mode x = some r ∧ r.shape = padShape a.shape widths ∧
      ∀ (j : List Nat) (hj : InBounds j r.shape),
        ∃ h, r[j] = a[padSourceIdx mode a.shape widths j]'h := by
  have hall : ((a.shape.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) = true := by
    rw [List.all_eq_true]
    intro p hp
    rcases hz p hp with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  refine ⟨padFrom mode 0 a widths, by unfold pad?; simp only [hw, ↓reduceDIte, hm, ↓reduceIte, hall], ?_, ?_⟩
  · obtain ⟨hs, -⟩ := padFrom_spec mode widths 0 a (by simp [hw])
    rw [hs]
    simpa using padFromShape_eq_padShape hw hz
  · intro j hj
    obtain ⟨-, hg⟩ := padFrom_spec mode widths 0 a (by simp [hw])
    obtain ⟨h, e⟩ := hg j hj
    simp only [List.take_zero, List.drop_zero, List.nil_append] at h e
    exact ⟨h, e⟩

/-! ### The mode `constant` -/

/-- The multi-index of `a` padded by `widths` of the multi-index `j` of `a`. -/
@[expose] def padShift (widths : List (Nat × Nat)) (j : List Nat) : List Nat :=
  (widths.zip j).map fun (w, i) => w.1 + i

theorem source_padSlices : {s : Shape} → {widths : List (Nat × Nat)} → {j : List Nat} →
    s.length = widths.length → j.length = s.length →
    AxisSel.source (padSlices s widths) j = padShift widths j
  | [], [], [], _, _ => rfl
  | n :: s, w :: ws, i :: is, hl, hj => by
    have ih := source_padSlices (s := s) (widths := ws) (j := is) (by simpa using hl)
      (by simpa using hj)
    simp only [padSlices] at ih
    simp only [padSlices, padShift, List.zip_cons_cons, List.map_cons, AxisSel.source, ih]
    congr 1
    lia
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, hj => by simp at hj
  | _ :: _, _ :: _, [], _, hj => by simp at hj

theorem injective_padSlices : (s : Shape) → (widths : List (Nat × Nat)) →
    AxisSel.Injective (padSlices s widths)
  | [], _ => trivial
  | _ :: _, [] => trivial
  | n :: s, w :: ws => by
    have ih := injective_padSlices s ws
    simp only [padSlices] at ih
    simp only [padSlices, List.zip_cons_cons, List.map_cons, AxisSel.Injective]
    exact ⟨Or.inl (by decide), ih⟩

@[simp] theorem shape_padConstant (a : NDArray α) (widths : List (Nat × Nat))
    (hw : a.ndim = widths.length) (x : α) :
    (a.padConstant widths hw x).shape = padShape a.shape widths := by
  simp [padConstant]

/-- In the mode `constant`, the entries of `a` are shifted by the widths before them. -/
theorem getElem_padConstant_shift (a : NDArray α) (widths : List (Nat × Nat))
    (hw : a.ndim = widths.length) (x : α) (j : List Nat) (hj : InBounds j a.shape) :
    ∃ h, (a.padConstant widths hw x)[padShift widths j]'h = a[j] := by
  have hj' : InBounds j (AxisSel.outShape (padSlices a.shape widths)) := by
    rwa [outShape_padSlices hw]
  have hsrc := source_padSlices (s := a.shape) (widths := widths) (j := j) hw hj.length_eq
  have h := getElem_setIndex_source (full (padShape a.shape widths) x) (padSlices a.shape widths)
    (by rw [shape_full]; exact valid_padSlices hw) a
    (by rw [outShape_padSlices hw]; exact broadcastsTo_refl _) (injective_padSlices _ _) j hj'
  have hb := AxisSel.inBounds_source (valid_padSlices hw) hj'
  have hb' : InBounds (AxisSel.source (padSlices a.shape widths) j)
      (a.padConstant widths hw x).shape := by simpa using hb
  refine ⟨hsrc ▸ hb', ?_⟩
  have e := getElem_congr (a := a.padConstant widths hw x) hsrc hb'
  rw [← e]
  exact h.trans (getElem_congr (broadcastIndex_self hj) _)

/-- In the mode `constant`, the entries that do not come from `a` are the value `x`. -/
theorem getElem_padConstant_of_not_shift (a : NDArray α) (widths : List (Nat × Nat))
    (hw : a.ndim = widths.length) (x : α) (i : List Nat)
    (hi : InBounds i (a.padConstant widths hw x).shape)
    (hns : ∀ j, InBounds j a.shape → padShift widths j ≠ i) :
    (a.padConstant widths hw x)[i] = x := by
  have e : a.padConstant widths hw x = (full (padShape a.shape widths) x).setIndex
      (padSlices a.shape widths) (by rw [shape_full]; exact valid_padSlices hw) a
      (by rw [outShape_padSlices hw]; exact broadcastsTo_refl _) := rfl
  rw [getElem_of_eq e, getElem_setIndex_of_not_mem]
  · exact getElem_full ..
  · intro j hj
    rw [outShape_padSlices hw] at hj
    rw [source_padSlices hw hj.length_eq]
    exact hns j hj

/-- In the mode `constant`, `pad?` is `padConstant`. -/
theorem pad?_constant (a : NDArray α) (widths : List (Nat × Nat)) (x : α)
    (hw : a.ndim = widths.length) :
    a.pad? widths .constant x = some (a.padConstant widths hw x) := by
  simp [pad?, hw]

theorem pad?_eq_none_of_length (a : NDArray α) (widths : List (Nat × Nat)) (mode : PadMode) (x : α)
    (hw : a.ndim ≠ widths.length) : a.pad? widths mode x = none := by
  simp [pad?, hw]

end NDArray

end Numeric
