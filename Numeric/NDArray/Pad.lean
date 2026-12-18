/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Split
public import Numeric.Properties.NDArray.Index
import all Numeric.NDArray.Basic
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.Index
import all Numeric.NDArray.Split

/-!
# `pad`

NumPy's `pad(a, pad_width, mode)`, with `b` entries before and `e` entries after the entries of each
axis, for the modes `constant` (with a scalar value), `edge`, `reflect`, `symmetric` and `wrap`.

* In the mode `constant`, the entry at `i` is the entry of `a` at `padUnshift widths i` inside the
  copy of `a` (`PadInterior`), and the value outside.
* In the other modes, every entry of the result is an entry of `a`: along each axis, the position
  `p` (counted from the first entry of `a`, negative before it) comes from the position
  `padSource mode n p` of `a` (`padSourceIdx`). `reflect` and `symmetric` extend `a` periodically,
  with periods `2n - 2` and `2n`, as NumPy's repeated reflections do when the padding is longer than
  the axis.

`pad?` is this specification, an `ofFn` or a `gather`. Its code, `padImpl?` (substituted by the
`@[csimp]` theorem `pad?_eq_padImpl?`), writes the entries of `a` into `full` of the value with
`setIndex` through one slice per axis (`padConstant`) in the mode `constant`, and computes one
`take` per axis (`padFrom`) in the other modes. `getElem_padConstant` and `padFrom_spec` give their
entries.
-/

public section

universe u

namespace Numeric

/-- The modes of `pad`. -/
inductive PadMode where
  | constant | edge | reflect | symmetric | wrap
deriving @[expose] DecidableEq, Repr

/-- The position of `a`, along an axis of length `n > 0`, of the position `p` of the padded axis
counted from the first entry of `a` (`padSource_lt`). Not used for `constant`. -/
@[expose] def padSource (mode : PadMode) (n : Nat) (p : Int) : Nat :=
  match mode with
  | .constant | .edge => if p < 0 then 0 else min p.toNat (n - 1)
  | .wrap => (p % n).toNat
  | .symmetric =>
    let r := (p % (2 * n : Nat)).toNat
    if r < n then r else 2 * n - 1 - r
  | .reflect =>
    if n = 1 then 0
    else
      let r := (p % (2 * n - 2 : Nat)).toNat
      if r < n then r else 2 * n - 2 - r

theorem padSource_lt (mode : PadMode) {n : Nat} (hn : 0 < n) (p : Int) : padSource mode n p < n := by
  cases mode with
  | constant | edge => simp only [padSource]; split <;> lia
  | wrap =>
    simp only [padSource]
    have h1 := Int.emod_nonneg p (b := (n : Int)) (by lia)
    have h2 := Int.emod_lt_of_pos p (b := (n : Int)) (by lia)
    lia
  | symmetric =>
    simp only [padSource]
    have h1 := Int.emod_nonneg p (b := ((2 * n : Nat) : Int)) (by lia)
    have h2 := Int.emod_lt_of_pos p (b := ((2 * n : Nat) : Int)) (by lia)
    split <;> lia
  | reflect =>
    simp only [padSource]
    split
    · exact hn
    · have h1 := Int.emod_nonneg p (b := ((2 * n - 2 : Nat) : Int)) (by lia)
      have h2 := Int.emod_lt_of_pos p (b := ((2 * n - 2 : Nat) : Int)) (by lia)
      split <;> lia

/-- The positions of `a` of the `b + n + e` positions of a padded axis of length `n > 0`. -/
@[expose] def padIndices (mode : PadMode) (n b e : Nat) : NDArray Int :=
  NDArray.ofArray [b + n + e] (Array.ofFn fun k : Fin (b + n + e) =>
    ((padSource mode n ((k : Nat) - (b : Int)) : Nat) : Int)) (by simp)

theorem padIndices_valid (mode : PadMode) {n : Nat} (hn : 0 < n) (b e : Nat) :
    IndicesIn (padIndices mode n b e) n := by
  intro x hx
  simp only [padIndices, NDArray.toList, NDArray.toArray_ofArray, Array.toList_ofFn,
    List.mem_ofFn] at hx
  obtain ⟨k, rfl⟩ := hx
  have := padSource_lt mode hn ((k : Nat) - (b : Int))
  constructor <;> lia

/-- The resolved index of the entries of `a` in an array padded by `widths`: the slice
`[b, b + n)` of each axis. -/
@[expose] def padSlices (s : Shape) (widths : List (Nat × Nat)) : List AxisSel :=
  (s.zip widths).map fun (n, w) => .range w.1 1 n

/-- The shape of `a` padded by `widths`. -/
@[expose] def padShape (s : Shape) (widths : List (Nat × Nat)) : Shape :=
  (s.zip widths).map fun (n, w) => w.1 + n + w.2

theorem outShape_padSlices : {s : Shape} → {widths : List (Nat × Nat)} →
    s.length = widths.length → AxisSel.outShape (padSlices s widths) = s
  | [], [], _ => rfl
  | n :: s, w :: ws, h => by
    have ih := outShape_padSlices (s := s) (widths := ws) (by simpa using h)
    simp only [padSlices] at ih
    simp only [padSlices, List.zip_cons_cons, List.map_cons, AxisSel.outShape, ih]

theorem valid_padSlices : {s : Shape} → {widths : List (Nat × Nat)} →
    s.length = widths.length → AxisSel.Valid (padSlices s widths) (padShape s widths)
  | [], [], _ => trivial
  | n :: s, w :: ws, h => by
    have ih := valid_padSlices (s := s) (widths := ws) (by simpa using h)
    simp only [padSlices, padShape] at ih
    simp only [padSlices, padShape, List.zip_cons_cons, List.map_cons, AxisSel.Valid]
    exact ⟨fun k hk => by constructor <;> lia, ih⟩

namespace NDArray

variable {α : Type u} [Storage α]

/-- `a` padded by `widths` (one pair per axis) with the value `x`. -/
def padConstant (a : NDArray α) (widths : List (Nat × Nat)) (hw : a.ndim = widths.length)
    (x : α) : NDArray α :=
  (full (padShape a.shape widths) x).setIndex (padSlices a.shape widths)
    (by rw [shape_full]; exact valid_padSlices hw)
    a (by rw [outShape_padSlices hw]; exact broadcastsTo_refl _)

/-- Pads the axes `d, d + 1, …` of `a` by `widths` in a mode other than `constant`, one `take` per
axis. An axis of length `0` with nonzero widths is left unchanged (`pad?` rejects it). -/
def padFrom (mode : PadMode) (d : Nat) (a : NDArray α) : List (Nat × Nat) → NDArray α
  | [] => a
  | w :: ws =>
    if h : d < a.ndim ∧ 0 < a.shape.getD d 0 then
      padFrom mode (d + 1)
        (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d h.1 (padIndices_valid mode h.2 _ _)) ws
    else padFrom mode (d + 1) a ws

end NDArray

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
        rw [ht, List.take_succ_append_cons (by simp; lia)]
      have htdrop : (a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
          (padIndices_valid mode hn _ _)).shape.drop (d + 1) = a.shape.drop (d + 1) := by
        rw [ht, List.drop_succ_append_cons (by simp; lia)]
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
          obtain ⟨p1, p2, p3⟩ := List.take_getD_drop_take_succ_append (R := padSourceIdx mode
            ((a.take (padIndices mode (a.shape.getD d 0) w.1 w.2) d hd
              (padIndices_valid mode hn _ _)).shape.drop (d + 1)) ws (j.drop (d + 1))) hjl
          rw [p1, p2, p3, htdrop, hdrop, List.drop_eq_getD_cons hjl]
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
          rw [hdrop, List.drop_eq_getD_cons hjl, List.take_succ_eq_append_getD hjl]
          simp only [padSourceIdx, hn0, ↓reduceIte, List.append_assoc, List.singleton_append]
        exact ⟨hidx ▸ h1, by rw [getElem_of_eq hP, e1]; exact getElem_congr hidx _⟩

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

/-- The multi-index of `a` of a multi-index `i` of `a` padded by `widths` in the mode `constant`,
inside the copy of `a`: each coordinate minus the width before it. -/
@[expose] def padUnshift : List (Nat × Nat) → List Nat → List Nat
  | w :: ws, i :: is => (i - w.1) :: padUnshift ws is
  | _, _ => []

/-- The multi-index `i` of an array of shape `s` padded by `widths` lies in the copy of the array:
`b ≤ i[d] < b + n` on each axis `d` of length `n` padded by `(b, e)`. -/
@[expose] def PadInterior : Shape → List (Nat × Nat) → List Nat → Prop
  | n :: s, w :: ws, i :: is => w.1 ≤ i ∧ i < w.1 + n ∧ PadInterior s ws is
  | _, _, _ => True

instance instDecidablePadInterior : (s : Shape) → (ws : List (Nat × Nat)) → (i : List Nat) →
    Decidable (PadInterior s ws i)
  | _ :: s, _ :: ws, _ :: is =>
    have := instDecidablePadInterior s ws is
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | [], _, _ => isTrue trivial
  | _ :: _, [], _ => isTrue trivial
  | _ :: _, _ :: _, [] => isTrue trivial

/-- `padShift` coordinate by coordinate. -/
theorem padShift_cons (w : Nat × Nat) (ws : List (Nat × Nat)) (i : Nat) (is : List Nat) :
    padShift (w :: ws) (i :: is) = (w.1 + i) :: padShift ws is := by
  simp [padShift]

/-- `padShape` axis by axis. -/
theorem padShape_cons (n : Nat) (s : Shape) (w : Nat × Nat) (ws : List (Nat × Nat)) :
    padShape (n :: s) (w :: ws) = (w.1 + n + w.2) :: padShape s ws := by
  simp [padShape]

/-- Inside the copy of `a`, `padUnshift` gives a multi-index of `a`. -/
theorem inBounds_padUnshift : ∀ {s : Shape} {ws : List (Nat × Nat)} {i : List Nat},
    s.length = ws.length → InBounds i (padShape s ws) → PadInterior s ws i →
    InBounds (padUnshift ws i) s
  | [], [], [], _, _, _ => trivial
  | n :: s, w :: ws, k :: is, hl, hi, hp => by
    rw [padShape_cons] at hi
    exact ⟨by have := hp.1; have := hp.2.1; lia, inBounds_padUnshift (by simpa using hl) hi.2 hp.2.2⟩
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, hi, _ => by simp [padShape] at hi
  | _ :: _, _ :: _, [], _, hi, _ => by rw [padShape_cons] at hi; exact hi.elim

/-- Inside the copy of `a`, shifting back the multi-index of `padUnshift` gives the multi-index. -/
theorem padShift_padUnshift : ∀ {s : Shape} {ws : List (Nat × Nat)} {i : List Nat},
    s.length = ws.length → InBounds i (padShape s ws) → PadInterior s ws i →
    padShift ws (padUnshift ws i) = i
  | [], [], [], _, _, _ => rfl
  | n :: s, w :: ws, k :: is, hl, hi, hp => by
    rw [padShape_cons] at hi
    simp only [padUnshift, padShift_cons]
    rw [padShift_padUnshift (by simpa using hl) hi.2 hp.2.2]
    have := hp.1
    congr 1
    lia
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, hi, _ => by simp [padShape] at hi
  | _ :: _, _ :: _, [], _, hi, _ => by rw [padShape_cons] at hi; exact hi.elim

/-- The entries of `a` land inside its copy. -/
theorem padInterior_padShift : ∀ {s : Shape} {ws : List (Nat × Nat)} {j : List Nat},
    s.length = ws.length → InBounds j s → PadInterior s ws (padShift ws j)
  | [], [], [], _, _ => trivial
  | n :: s, w :: ws, k :: is, hl, hj => by
    rw [padShift_cons]
    exact ⟨by lia, by have := hj.1; lia, padInterior_padShift (by simpa using hl) hj.2⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, hj => hj.elim
  | _ :: _, _ :: _, [], _, hj => hj.elim

/-- In the modes other than `constant`, the source multi-index is a multi-index of `a`. -/
theorem inBounds_padSourceIdx (mode : PadMode) : ∀ {s : Shape} {ws : List (Nat × Nat)} {i : List Nat},
    s.length = ws.length → InBounds i (padFromShape s ws) → InBounds (padSourceIdx mode s ws i) s
  | [], [], [], _, _ => trivial
  | n :: s, w :: ws, k :: is, hl, hi => by
    simp only [padFromShape] at hi
    simp only [padSourceIdx]
    refine ⟨?_, inBounds_padSourceIdx mode (by simpa using hl) hi.2⟩
    by_cases hn : n = 0
    · have := hi.1; simp [hn] at this
    · simp only [hn, ↓reduceIte]
      exact padSource_lt mode (by lia) _
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], [], _ :: _, _, hi => by simp [padFromShape] at hi
  | _ :: _, _ :: _, [], _, hi => by simp only [padFromShape] at hi; exact hi.elim

/-- In the mode `constant`, the entry at `i` is the entry of `a` at `padUnshift widths i` inside the
copy of `a` (`PadInterior`), and the value `x` outside. -/
theorem getElem_padConstant (a : NDArray α) (widths : List (Nat × Nat))
    (hw : a.ndim = widths.length) (x : α) (i : List Nat)
    (hi : InBounds i (a.padConstant widths hw x).shape) :
    (a.padConstant widths hw x)[i] =
      if h : PadInterior a.shape widths i then
        a[padUnshift widths i]'(inBounds_padUnshift hw (by simpa using hi) h)
      else x := by
  have hi' : InBounds i (padShape a.shape widths) := by simpa using hi
  split
  · rename_i h
    obtain ⟨hb, e⟩ := getElem_padConstant_shift a widths hw x (padUnshift widths i)
      (inBounds_padUnshift hw hi' h)
    rw [← e]
    exact getElem_congr (padShift_padUnshift hw hi' h).symm _
  · rename_i h
    apply getElem_padConstant_of_not_shift
    intro j hj he
    exact h (he ▸ padInterior_padShift hw hj)

theorem forall_of_all_padWidths {s : Shape} {widths : List (Nat × Nat)}
    (h : ((s.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) = true) :
    ∀ p ∈ s.zip widths, p.1 ≠ 0 ∨ (p.2.1 = 0 ∧ p.2.2 = 0) := by
  intro p hp
  have := List.all_eq_true.1 h p hp
  simp only [ne_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

/-- NumPy's `pad(a, pad_width, mode)` with the widths `(before, after)` of each axis and, in the mode
`constant`, the value `x`. In the mode `constant`, the entry at `i` is the entry of `a` at
`padUnshift widths i` inside the copy of `a` (`PadInterior`), and `x` outside; in the other modes,
the entry at `i` is the entry of `a` at `padSourceIdx mode a.shape widths i`. `none` where NumPy
raises: not one pair of widths per axis, or a nonzero width on an axis of length `0` in a mode other
than `constant`. This is the specification; the code is `padImpl?` (`pad?_eq_padImpl?`). -/
@[expose] noncomputable def pad? (a : NDArray α) (widths : List (Nat × Nat))
    (mode : PadMode := .constant) (x : α) : Option (NDArray α) :=
  if hw : a.ndim = widths.length then
    if mode = .constant then
      some (ofFn (padShape a.shape widths) fun i hi =>
        if hp : PadInterior a.shape widths i then a[padUnshift widths i]'(inBounds_padUnshift hw hi hp)
        else x)
    else if hz : ((a.shape.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) then
      some (a.gather (padShape a.shape widths) (padSourceIdx mode a.shape widths) fun _ hi =>
        inBounds_padSourceIdx mode hw (by rwa [padFromShape_eq_padShape hw (forall_of_all_padWidths hz)]))
    else none
  else none

/-- The code of `pad?`: in the mode `constant`, `full` of the value, where the entries of `a` are
written by `setIndex` (`padConstant`); in the other modes, one `take` per axis (`padFrom`). -/
def padImpl? (a : NDArray α) (widths : List (Nat × Nat)) (mode : PadMode := .constant) (x : α) :
    Option (NDArray α) :=
  if hw : a.ndim = widths.length then
    if mode = .constant then some (a.padConstant widths hw x)
    else if (a.shape.zip widths).all (fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) then
      some (padFrom mode 0 a widths)
    else none
  else none

/-- The code of `pad?` computes `pad?`. -/
@[csimp] theorem pad?_eq_padImpl? : @pad? = @padImpl? := by
  funext α _ a widths mode x
  unfold pad? padImpl?
  by_cases hw : a.ndim = widths.length
  · simp only [hw, ↓reduceDIte]
    by_cases hm : mode = .constant
    · subst hm
      simp only [↓reduceIte, Option.some.injEq]
      refine NDArray.ext (shape_padConstant a widths hw x).symm fun i hi _ => ?_
      rw [getElem_padConstant]
      simp only [getElem_ofFn]
    · simp only [hm, ↓reduceIte]
      by_cases hz : ((a.shape.zip widths).all fun (n, w) => n ≠ 0 || (w.1 = 0 && w.2 = 0)) = true
      · simp only [hz, ↓reduceDIte, ↓reduceIte, Option.some.injEq]
        obtain ⟨hs, hg⟩ := padFrom_spec mode widths 0 a (by simp [hw])
        refine NDArray.ext ?_ fun i hi hi' => ?_
        · rw [hs]
          simpa using (padFromShape_eq_padShape hw (forall_of_all_padWidths hz)).symm
        · obtain ⟨h, e⟩ := hg i hi'
          simp only [List.take_zero, List.drop_zero, List.nil_append] at h e
          rw [e]
          simp only [getElem_gather]
      · simp only [hz, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  · simp only [hw, ↓reduceDIte]

end NDArray

end Numeric
