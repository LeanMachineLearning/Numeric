/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# Broadcasting

NumPy's broadcasting rules, as in the array API standard: two shapes are aligned on their last axes;
aligned axes must have the same length or one of them must have length `1`; missing leading axes
count as axes of length `1`.

* `BroadcastsTo s r`: an array of shape `s` can be broadcast to the shape `r`.
* `broadcastShapes s t`: the common shape of `s` and `t`, if there is one.
* `broadcastIndex s j`: the multi-index of the entry of an array of shape `s` that broadcasting
  places at the multi-index `j` of the larger shape.
* `NDArray.broadcastTo` and `NDArray.zipWith` broadcast arrays, and the arithmetic operators on
  arrays (`+`, `-`, `*`, `/`, …) are built on `zipWith`.

`broadcastTo`, `broadcastIfNeeded`, `zipWith` and `zipWithSame` are specifications, built with
`ofFn` from `broadcastIndex`. Their code is in `*Impl` twins, substituted by `@[csimp]` theorems:
an affine gather for `broadcastTo`, and for the zips the kernels `zipWithRows`, `zipWithIntoLeft`
and `zipWithIntoRight`, which read the broadcast arguments row by row without materializing them.
The `?` and `!` versions and the arithmetic operators are compositions of these specifications,
exposed so that the kernel evaluates them.
-/

public section

universe u v w

namespace Numeric

/-! ### Shapes -/

/-- `BroadcastCompat s t`: `s` and `t` have the same length, and each axis of `s` has the length of
the corresponding axis of `t` or length `1`. -/
@[expose] def BroadcastCompat : Shape → Shape → Prop
  | [], [] => True
  | a :: s, b :: t => (a = b ∨ a = 1) ∧ BroadcastCompat s t
  | _, _ => False

@[simp] theorem broadcastCompat_nil_nil : BroadcastCompat [] [] ↔ True := Iff.rfl

@[simp] theorem broadcastCompat_cons_cons {a b : Nat} {s t : Shape} :
    BroadcastCompat (a :: s) (b :: t) ↔ (a = b ∨ a = 1) ∧ BroadcastCompat s t := Iff.rfl

@[simp] theorem broadcastCompat_nil_cons {b : Nat} {t : Shape} :
    BroadcastCompat [] (b :: t) ↔ False := Iff.rfl

@[simp] theorem broadcastCompat_cons_nil {a : Nat} {s : Shape} :
    BroadcastCompat (a :: s) [] ↔ False := Iff.rfl

instance instDecidableBroadcastCompat : (s t : Shape) → Decidable (BroadcastCompat s t)
  | [], [] => isTrue trivial
  | a :: s, b :: t =>
    have := instDecidableBroadcastCompat s t
    inferInstanceAs (Decidable ((a = b ∨ a = 1) ∧ BroadcastCompat s t))
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun

theorem BroadcastCompat.length_eq : {s t : Shape} → BroadcastCompat s t → s.length = t.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.length_eq]

theorem broadcastCompat_refl : (s : Shape) → BroadcastCompat s s
  | [] => trivial
  | _ :: s => ⟨Or.inl rfl, broadcastCompat_refl s⟩

theorem broadcastCompat_replicate_one : (t : Shape) →
    BroadcastCompat (List.replicate t.length 1) t
  | [] => trivial
  | _ :: t => ⟨Or.inr rfl, broadcastCompat_replicate_one t⟩

theorem broadcastCompat_append {s s' t t' : Shape} (h : BroadcastCompat s t)
    (h' : BroadcastCompat s' t') : BroadcastCompat (s ++ s') (t ++ t') := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t => exact ⟨h.1, ih h.2⟩

theorem BroadcastCompat.append_right {s s' t t' : Shape} (h : BroadcastCompat (s ++ s') (t ++ t'))
    (hl : s.length = t.length) : BroadcastCompat s' t' := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t => exact ih h.2 (by simpa using hl)

/-- `BroadcastsTo s r`: an array of shape `s` can be broadcast to the shape `r`. The shape `s` has at
most as many axes as `r`, and once both are aligned on their last axes, each axis of `s` has the
length of the corresponding axis of `r` or length `1`. -/
@[expose] def BroadcastsTo (s r : Shape) : Prop :=
  s.length ≤ r.length ∧ BroadcastCompat s (r.drop (r.length - s.length))

instance (s r : Shape) : Decidable (BroadcastsTo s r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `s` padded on the left with axes of length `1`, to `n` axes. -/
@[expose] def padLeft (s : Shape) (n : Nat) : Shape := List.replicate (n - s.length) 1 ++ s

@[simp] theorem length_padLeft (s : Shape) (n : Nat) : (padLeft s n).length = max n s.length := by
  simp [padLeft]
  lia

theorem broadcastsTo_iff_padLeft {s r : Shape} :
    BroadcastsTo s r ↔ s.length ≤ r.length ∧ BroadcastCompat (padLeft s r.length) r := by
  unfold BroadcastsTo padLeft
  have hkr : r.length - s.length ≤ r.length := Nat.sub_le _ _
  generalize r.length - s.length = k at *
  have hsplit := List.take_append_drop k r
  have hlen : (r.take k).length = k := by simp; lia
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    have hrep : BroadcastCompat (List.replicate k 1) (r.take k) := by
      have := broadcastCompat_replicate_one (r.take k)
      rwa [hlen] at this
    rw [← hsplit]
    exact broadcastCompat_append hrep h
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    rw [← hsplit] at h
    exact h.append_right (by simp; lia)

/-- The common shape of two compatible shapes, computed axis by axis on shapes of the same length:
equal lengths stay, and a length `1` gives way to the other length. -/
@[expose] def broadcastCombine : Shape → Shape → Option Shape
  | [], [] => some []
  | a :: s, b :: t =>
    if a = b ∨ b = 1 then (a :: ·) <$> broadcastCombine s t
    else if a = 1 then (b :: ·) <$> broadcastCombine s t
    else none
  | _, _ => none

theorem broadcastCombine_spec : {s t r : Shape} → broadcastCombine s t = some r →
    BroadcastCompat s r ∧ BroadcastCompat t r
  | [], [], r, h => by simp [broadcastCombine] at h; subst h; simp
  | a :: s, b :: t, r, h => by
    simp only [broadcastCombine] at h
    split at h
    · rename_i hab
      cases hst : broadcastCombine s t with
      | none => simp [hst] at h
      | some r' =>
        simp [hst] at h
        subst h
        have := broadcastCombine_spec hst
        refine ⟨⟨Or.inl rfl, this.1⟩, ⟨?_, this.2⟩⟩
        lia
    · split at h
      · rename_i hab ha
        cases hst : broadcastCombine s t with
        | none => simp [hst] at h
        | some r' =>
          simp [hst] at h
          subst h
          have := broadcastCombine_spec hst
          exact ⟨⟨Or.inr ha, this.1⟩, ⟨Or.inl rfl, this.2⟩⟩
      · simp at h
  | [], _ :: _, _, h => by simp [broadcastCombine] at h
  | _ :: _, [], _, h => by simp [broadcastCombine] at h

/-- The shape to which two arrays of shapes `s` and `t` broadcast, if there is one. -/
@[expose] def broadcastShapes (s t : Shape) : Option Shape :=
  broadcastCombine (padLeft s (max s.length t.length)) (padLeft t (max s.length t.length))

theorem broadcastsTo_of_broadcastShapes {s t r : Shape} (h : broadcastShapes s t = some r) :
    BroadcastsTo s r ∧ BroadcastsTo t r := by
  have hc := broadcastCombine_spec h
  have hl : r.length = max s.length t.length := by
    rw [← hc.1.length_eq, length_padLeft]; lia
  rw [broadcastsTo_iff_padLeft, broadcastsTo_iff_padLeft, hl]
  exact ⟨⟨by lia, hc.1⟩, ⟨by lia, hc.2⟩⟩

theorem broadcastShapes_self (s : Shape) : broadcastShapes s s = some s := by
  have : ∀ s : Shape, broadcastCombine s s = some s := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => simp [broadcastCombine, ih]
  simp [broadcastShapes, padLeft, this]

/-! ### Indices -/

/-- Replaces by `0` the entries of `j` along the axes of `s` of length `1`. -/
@[expose] def broadcastIndexAux : Shape → List Nat → List Nat
  | a :: s, j :: js => (if a = 1 then 0 else j) :: broadcastIndexAux s js
  | _, _ => []

/-- The multi-index of the entry of an array of shape `s` that broadcasting places at the
multi-index `j` of a larger shape: drop the leading entries of `j`, and use `0` along the axes of `s`
of length `1`. -/
@[expose] def broadcastIndex (s : Shape) (j : List Nat) : List Nat :=
  broadcastIndexAux s (j.drop (j.length - s.length))

theorem InBounds.drop {i : List Nat} {s : Shape} (h : InBounds i s) (k : Nat) :
    InBounds (i.drop k) (s.drop k) := by
  induction k generalizing i s with
  | zero => simpa
  | succ k ih =>
    cases i with
    | nil => cases s <;> simp_all
    | cons a i =>
      cases s with
      | nil => simp at h
      | cons n s => simpa using ih h.2

theorem inBounds_broadcastIndexAux : {s r : Shape} → {j : List Nat} → BroadcastCompat s r →
    InBounds j r → InBounds (broadcastIndexAux s j) s
  | [], [], [], _, _ => trivial
  | a :: s, b :: r, j :: js, hc, hj => by
    refine ⟨?_, inBounds_broadcastIndexAux hc.2 hj.2⟩
    split
    · lia
    · rcases hc.1 with h | h
      · exact h ▸ hj.1
      · contradiction
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem inBounds_broadcastIndex {s r : Shape} {j : List Nat} (h : BroadcastsTo s r)
    (hj : InBounds j r) : InBounds (broadcastIndex s j) s := by
  unfold broadcastIndex
  rw [hj.length_eq]
  exact inBounds_broadcastIndexAux h.2 (hj.drop _)

theorem broadcastShapes_of_eq {s t : Shape} (h : s = t) : broadcastShapes s t = some t := by
  rw [h, broadcastShapes_self]

theorem broadcastIndexAux_self : {s : Shape} → {j : List Nat} → InBounds j s →
    broadcastIndexAux s j = j
  | [], [], _ => rfl
  | a :: s, j :: js, hj => by
    simp only [broadcastIndexAux, broadcastIndexAux_self hj.2, List.cons.injEq, and_true]
    split
    · have := hj.1; lia
    · rfl

theorem broadcastIndex_self {s : Shape} {j : List Nat} (hj : InBounds j s) :
    broadcastIndex s j = j := by
  simp [broadcastIndex, hj.length_eq, broadcastIndexAux_self hj]

/-! ### Strides -/

open Shape

/-- The strides of broadcasting the shape `s` to a shape with `rlen` axes: `0` along the leading
axes and the axes of `s` of length `1`, the row-major strides of `s` elsewhere. -/
@[expose] def broadcastStrides (s : Shape) (rlen : Nat) : List Int :=
  List.replicate (rlen - s.length) 0 ++
    List.zipWith (fun n c => if n = 1 then 0 else c) s (cstrides s)

theorem length_broadcastStrides {s : Shape} {rlen : Nat} (h : s.length ≤ rlen) :
    (broadcastStrides s rlen).length = rlen := by
  simp [broadcastStrides]
  lia

theorem dot_broadcastIndexAux : ∀ (s : Shape) (j : List Nat), j.length = s.length →
    dot (broadcastIndexAux s j) (cstrides s) =
      dot j (List.zipWith (fun n c => if n = 1 then 0 else c) s (cstrides s))
  | [], [], _ => by simp [broadcastIndexAux]
  | n :: s, x :: j, h => by
    simp only [broadcastIndexAux, cstrides, List.zipWith_cons_cons, dot_cons_cons]
    rw [dot_broadcastIndexAux s j (by simpa using h)]
    split <;> simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The broadcasting certificate: the row-major position of the source entry of `j` is the dot
product of `j` with the broadcasting strides. -/
theorem flatIndex_broadcastIndex {s : Shape} {j : List Nat} (h : s.length ≤ j.length) :
    (flatIndex s (broadcastIndex s j) : Int) = 0 + dot j (broadcastStrides s j.length) := by
  rw [flatIndex_eq_dot, broadcastIndex, dot_broadcastIndexAux _ _ (by simp; lia), broadcastStrides,
    dot_eq_of_length _ (by lia), Int.zero_add]

theorem nonneg_of_mem_cstrides : ∀ {s : Shape} {x : Int}, x ∈ cstrides s → 0 ≤ x
  | [], _, h => by simp [cstrides] at h
  | _ :: s, x, h => by
    simp only [cstrides, List.mem_cons] at h
    rcases h with rfl | h
    · lia
    · exact nonneg_of_mem_cstrides h

theorem nonneg_of_mem_broadcastStrides {s : Shape} {rlen : Nat} {x : Int}
    (h : x ∈ broadcastStrides s rlen) : 0 ≤ x := by
  simp only [broadcastStrides, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | h
  · exact Int.le_refl 0
  · rw [List.mem_iff_getElem] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [List.getElem_zipWith]
    split
    · exact Int.le_refl 0
    · exact nonneg_of_mem_cstrides (List.getElem_mem _)

/-! ### Broadcasting row by row

The broadcasting kernels combine arrays broadcast to a shape `r ≠ []` without materializing the
broadcast arrays. Row `q` of the result holds the entries at `unflattenIndex r.dropLast q ++ [l]`;
the source entry of the entry `l` of the row is at position `bcastPos base step l = base + l * step`
in the buffer of an argument, where `base = bcastRowBase s r q` is computed once per row and
`step = bcastStep s r` (`0` along a broadcast axis, `1` otherwise) once per call. -/

/-- The broadcasting strides of `s` to `r`, without the last axis: the strides between rows. -/
def bcastRowStrides (s r : Shape) : List Int := (broadcastStrides s r.length).dropLast

/-- The position of the first entry of row `q` of the shape `rd ++ [n]`, for the strides `st` of the
axes of `rd`. The kernels compute `rd` and `st` once per call and this once per row. -/
def rowBase (rd : Shape) (st : List Int) (q : Nat) : Nat := (dot (unflattenIndex rd q) st).toNat

/-- The position, in the buffer of an array of shape `s` broadcast to `r`, of the first entry of row
`q` of `r`. -/
abbrev bcastRowBase (s r : Shape) (q : Nat) : Nat := rowBase r.dropLast (bcastRowStrides s r) q

/-- The distance, in the buffer of an array of shape `s` broadcast to `r`, between the source
entries of two consecutive entries along the last axis of `r`. -/
def bcastStep (s r : Shape) : Nat := ((broadcastStrides s r.length).getLast?.getD 0).toNat

/-- `base + l * step`, without a multiplication when `step` is `0` or `1`, which are the steps of
broadcasting. -/
@[inline] def bcastPos (base step l : Nat) : Nat :=
  if step = 0 then base else if step = 1 then base + l else base + l * step

theorem bcastPos_eq_add (base step l : Nat) : bcastPos base step l = base + l * step := by
  unfold bcastPos
  split
  · subst_vars; simp
  · split
    · subst_vars; simp
    · rfl

@[simp] theorem bcastPos_zero (base step : Nat) : bcastPos base step 0 = base := by
  simp [bcastPos_eq_add]

theorem bcastPos_bcastRowBase {s r : Shape} (h : s.length ≤ r.length) (hr : r ≠ []) (q l : Nat) :
    bcastPos (bcastRowBase s r q) (bcastStep s r) l =
      flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l])) := by
  have hr0 : 0 < r.length := List.length_pos_iff.2 hr
  have key : ∀ l' : Nat, (flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l'])) : Int) =
      0 + dot (unflattenIndex r.dropLast q ++ [l']) (broadcastStrides s r.length) := by
    intro l'
    have hl : (unflattenIndex r.dropLast q ++ [l']).length = r.length := by simp; lia
    rw [flatIndex_broadcastIndex (by rw [hl]; exact h), hl]
  have hnonneg : ∀ x ∈ broadcastStrides s r.length, 0 ≤ x := fun _ hx =>
    nonneg_of_mem_broadcastStrides hx
  have hlen : (broadcastStrides s r.length).length = r.length := length_broadcastStrides h
  unfold bcastRowBase rowBase bcastRowStrides bcastStep
  generalize broadcastStrides s r.length = st at key hnonneg hlen ⊢
  have hst0 : st ≠ [] := by
    intro h0; rw [h0] at hlen; exact hr (List.eq_nil_of_length_eq_zero hlen.symm)
  have hsplit : st = st.dropLast ++ [st.getLast?.getD 0] := by
    rw [List.getLast?_eq_some_getLast hst0, Option.getD_some]
    exact (List.dropLast_concat_getLast hst0).symm
  have hj' : (unflattenIndex r.dropLast q).length = st.dropLast.length := by simp [hlen]
  have key' : ∀ l' : Nat, (flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l'])) : Int) =
      dot (unflattenIndex r.dropLast q) st.dropLast + l' * st.getLast?.getD 0 := by
    intro l'
    rw [key l']
    conv => lhs; rw [hsplit]
    rw [dot_append hj']
    simp
  have h0 := key' 0
  have hsL : 0 ≤ st.getLast?.getD 0 := by
    cases hl : st.getLast? with
    | none => exact Int.le_refl 0
    | some x => exact hnonneg x (List.mem_of_getLast? hl)
  rw [bcastPos_eq_add]
  have := key' l
  simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero] at h0
  have hb : 0 ≤ dot (unflattenIndex r.dropLast q) st.dropLast := by
    rw [← h0]; exact Int.natCast_nonneg _
  have e : ((l * (st.getLast?.getD 0).toNat : Nat) : Int) = (l : Int) * st.getLast?.getD 0 := by
    push_cast; rw [Int.toNat_of_nonneg hsL]
  generalize (l : Int) * st.getLast?.getD 0 = m at *
  lia

theorem inBounds_unflattenIndex_append {r : Shape} (hr : r ≠ []) {q l : Nat}
    (hq : q < size r.dropLast) (hl : l < r.getLast hr) :
    InBounds (unflattenIndex r.dropLast q ++ [l]) r := by
  have := inBounds_append (inBounds_unflattenIndex hq) (show InBounds [l] [r.getLast hr] from ⟨hl, trivial⟩)
  rwa [← eq_dropLast_append_getLast hr] at this

theorem bcastPos_lt {s r : Shape} (h : BroadcastsTo s r) (hr : r ≠ []) {q l : Nat}
    (hq : q < size r.dropLast) (hl : l < r.getLast hr) :
    bcastPos (bcastRowBase s r q) (bcastStep s r) l < size s := by
  rw [bcastPos_bcastRowBase h.1 hr]
  exact flatIndex_lt (inBounds_broadcastIndex h (inBounds_unflattenIndex_append hr hq hl))

/-! ### Arrays -/

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- Broadcasts `a` to the shape `r`: the entry at `j` is the entry of `a` at
`broadcastIndex a.shape j`. This is the specification; the code is `broadcastToImpl`
(`broadcastTo_eq_broadcastToImpl`). -/
@[expose] noncomputable def broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  ofFn r fun j hj => a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h hj)

/-- `broadcastTo` as an affine gather, computed row by row. -/
@[specialize] def broadcastToImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  a.gatherCert r (broadcastIndex a.shape) (fun _ hj => inBounds_broadcastIndex h hj) 0
    (broadcastStrides a.shape r.length) (length_broadcastStrides h.1) fun j hj => by
      rw [flatIndex_broadcastIndex (by rw [hj.length_eq]; exact h.1), hj.length_eq]

/-- The code of `broadcastTo` computes `broadcastTo`. -/
@[csimp] theorem broadcastTo_eq_broadcastToImpl : @broadcastTo = @broadcastToImpl := by
  funext α _ a r h
  apply NDArray.ext (by simp only [broadcastTo, broadcastToImpl, shape_ofFn, shape_gatherCert])
  intro j _ _
  simp only [broadcastTo, broadcastToImpl, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

@[simp] theorem shape_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastTo r h).shape = r := by
  rfl

@[simp] theorem getElem_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastTo r h).shape) :
    (a.broadcastTo r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) :=
  getElem_ofFn ..

/-- Broadcasts `a` to the shape `r`: `broadcastTo`. This is the specification; the code is
`broadcastIfNeededImpl` (`broadcastIfNeeded_eq_broadcastIfNeededImpl`), which returns `a` itself if
it already has the shape `r`. -/
@[expose] noncomputable def broadcastIfNeeded (a : NDArray α) (r : Shape)
    (h : BroadcastsTo a.shape r) : NDArray α :=
  a.broadcastTo r h

/-- `broadcastIfNeeded`, returning `a` itself if it already has the shape `r`. -/
@[specialize] def broadcastIfNeededImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  if a.shape = r then a else a.broadcastTo r h

/-- The code of `broadcastIfNeeded` computes `broadcastIfNeeded`. -/
@[csimp] theorem broadcastIfNeeded_eq_broadcastIfNeededImpl :
    @broadcastIfNeeded = @broadcastIfNeededImpl := by
  funext α _ a r h
  unfold broadcastIfNeeded broadcastIfNeededImpl
  split
  · rename_i hr
    apply NDArray.ext (by simp [hr])
    intro j hj _
    rw [getElem_broadcastTo]
    exact getElem_congr (broadcastIndex_self (by simpa [hr] using hj)) _
  · rfl

@[simp] theorem shape_broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastIfNeeded r h).shape = r := by
  rfl

@[simp] theorem getElem_broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastIfNeeded r h).shape) :
    (a.broadcastIfNeeded r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) :=
  getElem_ofFn ..

/-- Broadcasts `a` to the shape `r`, if its shape allows it. -/
@[expose] def broadcastTo? (a : NDArray α) (r : Shape) : Option (NDArray α) :=
  if h : BroadcastsTo a.shape r then some (a.broadcastTo r h) else none

/-- The positions of the first entries of a row of `zipWithRows` in the buffers of its arguments,
with the bounds of the positions of the row's entries. -/
abbrev RowPair (a : NDArray α) (b : NDArray β) (n sa sb : Nat) :=
  {p : Nat × Nat // ∀ l < n, bcastPos p.1 sa l < Storage.size a.buf ∧
    bcastPos p.2 sb l < Storage.size b.buf}

/-- Combines `a` and `b` entry by entry after broadcasting them to the shape `r ≠ []`, row by row,
without materializing the broadcast arrays. -/
@[specialize] def zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) : NDArray γ :=
  let sa := bcastStep a.shape r
  let sb := bcastStep b.shape r
  let rd := r.dropLast
  let sta := bcastRowStrides a.shape r
  let stb := bcastRowStrides b.shape r
  { shape := r
    buf := Storage.ofFn2 (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨(rowBase rd sta q, rowBase rd stb q), fun _ hl =>
        ⟨a.size_buf ▸ bcastPos_lt ha hr hq hl, b.size_buf ▸ bcastPos_lt hb hr hq hl⟩⟩ :
          RowPair a b (r.getLast hr) sa sb))
      (fun p l hl => f (Storage.get a.buf (bcastPos p.1.1 sa l) (p.2 l hl).1)
        (Storage.get b.buf (bcastPos p.1.2 sb l) (p.2 l hl).2))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn]
      conv => rhs; rw [eq_dropLast_append_getLast hr]
      rw [size_append]
      simp }

@[simp] theorem shape_zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) :
    (zipWithRows f a b r ha hb hr).shape = r := by
  rfl

/-- The row-major position in `r ≠ []` of `j` splits into the position of its row and its last
entry. -/
theorem flatIndex_div_mod_getLast {r : Shape} (hr : r ≠ []) {j : List Nat} (hj : InBounds j r) :
    flatIndex r j / r.getLast hr = flatIndex r.dropLast j.dropLast ∧
      flatIndex r j % r.getLast hr = j.getLast?.getD 0 := by
  obtain ⟨hj1, hj2, hj3⟩ := inBounds_dropLast_append hr hj
  have hlen : j.dropLast.length = r.dropLast.length := hj1.length_eq
  have hflat : flatIndex r j =
      flatIndex r.dropLast j.dropLast * r.getLast hr + j.getLast?.getD 0 := by
    conv => lhs; rw [eq_dropLast_append_getLast hr, hj3]
    exact flatIndex_append_singleton hlen
  have hpos : 0 < r.getLast hr := by lia
  constructor
  · rw [hflat, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj2, Nat.zero_add]
  · rw [hflat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj2]

/-- The source entry in an array of shape `s` broadcast to `r ≠ []` of the entry at `j`. -/
theorem bcastPos_flatIndex {s r : Shape} (h : s.length ≤ r.length) (hr : r ≠ []) {j : List Nat}
    (hj : InBounds j r) :
    bcastPos (bcastRowBase s r (flatIndex r j / r.getLast hr)) (bcastStep s r)
        (flatIndex r j % r.getLast hr) = flatIndex s (broadcastIndex s j) := by
  obtain ⟨hq, hl⟩ := flatIndex_div_mod_getLast hr hj
  obtain ⟨hj1, -, hj3⟩ := inBounds_dropLast_append hr hj
  rw [hq, hl, bcastPos_bcastRowBase h hr, unflattenIndex_flatIndex hj1, ← hj3]

theorem getElem_zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWithRows f a b r ha hb hr).shape) :
    (zipWithRows f a b r ha hb hr)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex ha (by simpa using hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex hb (by simpa using hj))) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b)]
  simp only [toArray, zipWithRows, Storage.toArray_ofFn2, Array.getElem_ofFn, Storage.get_eq']
  congr 1
  · exact getElem_congr_idx (bcastPos_flatIndex ha.1 hr hj')
  · exact getElem_congr_idx (bcastPos_flatIndex hb.1 hr hj')

theorem size_eq_size_dropLast_mul {r : Shape} (hr : r ≠ []) :
    Shape.size r = Shape.size r.dropLast * r.getLast hr := by
  conv => lhs; rw [eq_dropLast_append_getLast hr]
  rw [size_append]
  simp

/-- The position of the first entry of a row in the buffer of `b`, with the bounds of the positions
of the row's entries. -/
abbrev RowBase (b : NDArray β) (n sb : Nat) :=
  {p : Nat // ∀ l < n, bcastPos p sb l < Storage.size b.buf}

/-- Combines `a`, of shape `r ≠ []`, with `b` broadcast to `r`, entry by entry, row by row, in place
in the buffer of `a` when it is not shared. -/
@[specialize] def zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) : NDArray α :=
  let sb := bcastStep b.shape r
  let rd := r.dropLast
  let stb := bcastRowStrides b.shape r
  if h0 : sb = 0 ∧ 0 < r.getLast hr then
    -- `b` is constant along each row: read its entry once per row.
    { shape := r
      buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
        (fun q hq => Storage.get b.buf (rowBase rd stb q) (by
          have := bcastPos_lt hb hr hq h0.2
          rw [bcastPos_zero] at this
          rw [b.size_buf]; exact this))
        (fun y _ _ x => f x y)
        a.buf (by rw [a.size_buf, har, size_eq_size_dropLast_mul hr])
      size_buf := by rw [Storage.size_mapRowsSame, a.size_buf, har] }
  else
  { shape := r
    buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨rowBase rd stb q, fun _ hl => b.size_buf ▸ bcastPos_lt hb hr hq hl⟩ :
        RowBase b (r.getLast hr) sb))
      (fun p l hl x => f x (Storage.get b.buf (bcastPos p.1 sb l) (p.2 l hl)))
      a.buf (by rw [a.size_buf, har, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf, har] }

/-- Combines `a` broadcast to `r ≠ []` with `b`, of shape `r`, entry by entry, row by row, in place
in the buffer of `b` when it is not shared. -/
@[specialize] def zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) : NDArray β :=
  let sa := bcastStep a.shape r
  let rd := r.dropLast
  let sta := bcastRowStrides a.shape r
  if h0 : sa = 0 ∧ 0 < r.getLast hr then
    -- `a` is constant along each row: read its entry once per row.
    { shape := r
      buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
        (fun q hq => Storage.get a.buf (rowBase rd sta q) (by
          have := bcastPos_lt ha hr hq h0.2
          rw [bcastPos_zero] at this
          rw [a.size_buf]; exact this))
        (fun x _ _ y => f x y)
        b.buf (by rw [b.size_buf, hbr, size_eq_size_dropLast_mul hr])
      size_buf := by rw [Storage.size_mapRowsSame, b.size_buf, hbr] }
  else
  { shape := r
    buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨rowBase rd sta q, fun _ hl => a.size_buf ▸ bcastPos_lt ha hr hq hl⟩ :
        RowBase a (r.getLast hr) sa))
      (fun p l hl y => f (Storage.get a.buf (bcastPos p.1 sa l) (p.2 l hl)) y)
      b.buf (by rw [b.size_buf, hbr, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, b.size_buf, hbr] }

@[simp] theorem shape_zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) :
    (zipWithIntoLeft f a b r har hb hr).shape = r := by
  unfold zipWithIntoLeft
  dsimp only
  split <;> rfl

theorem getElem_zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWithIntoLeft f a b r har hb hr).shape) :
    (zipWithIntoLeft f a b r har hb hr)[j] =
      f (a[j]'(by rw [har]; simpa using hj))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex hb (by simpa using hj))) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b)]
  have hpos := bcastPos_flatIndex hb.1 hr hj'
  by_cases h0 : bcastStep b.shape r = 0 ∧ 0 < r.getLast hr
  · simp only [toArray, zipWithIntoLeft, h0, and_self, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    rw [h0.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero] at hpos
    congr 1
    · exact getElem_congr_idx (by rw [har])
    · exact getElem_congr_idx hpos
  · simp only [toArray, zipWithIntoLeft, h0, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    congr 1
    · exact getElem_congr_idx (by rw [har])
    · exact getElem_congr_idx hpos

@[simp] theorem shape_zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) :
    (zipWithIntoRight f a b r ha hbr hr).shape = r := by
  unfold zipWithIntoRight
  dsimp only
  split <;> rfl

theorem getElem_zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) (j : List Nat)
    (hj : InBounds j (zipWithIntoRight f a b r ha hbr hr).shape) :
    (zipWithIntoRight f a b r ha hbr hr)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex ha (by simpa using hj)))
        (b[j]'(by rw [hbr]; simpa using hj)) := by
  have hj' : InBounds j r := by simpa using hj
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a), getElem_eq_toArray (a := b)]
  have hpos := bcastPos_flatIndex ha.1 hr hj'
  by_cases h0 : bcastStep a.shape r = 0 ∧ 0 < r.getLast hr
  · simp only [toArray, zipWithIntoRight, h0, and_self, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    rw [h0.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero] at hpos
    congr 1
    · exact getElem_congr_idx hpos
    · exact getElem_congr_idx (by rw [hbr])
  · simp only [toArray, zipWithIntoRight, h0, ↓reduceDIte, Storage.toArray_mapRowsSame,
      Array.getElem_mapFinIdx, Storage.mapRowsEntry, Storage.get_eq']
    congr 1
    · exact getElem_congr_idx hpos
    · exact getElem_congr_idx (by rw [hbr])

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape `r`: the entry
at `j` is `f` of the entries of `a` and `b` at `broadcastIndex a.shape j` and
`broadcastIndex b.shape j`. This is the specification; the code is `zipWithImpl`
(`zipWith_eq_zipWithImpl`). -/
@[expose] noncomputable def zipWith (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray γ :=
  ofFn r fun j hj =>
    f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1 hj))
      (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2 hj))

/-- `zipWith`, without index computations when the shapes are equal, and row by row otherwise. -/
@[specialize] def zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray γ :=
  if hs : a.shape = b.shape then
    -- Fast path: no index computation.
    zipWithSameShape f a b hs
  else if hr : r = [] then
    zipWithSameShape f (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1)
      (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2)
      (by rw [shape_broadcastIfNeeded, shape_broadcastIfNeeded])
  else
    -- Read the broadcast arguments row by row.
    zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1 (broadcastsTo_of_broadcastShapes h).2 hr

theorem shape_zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : (zipWithImpl f a b r h).shape = r := by
  unfold zipWithImpl
  split
  · rename_i hs
    rw [shape_zipWithSameShape]
    rw [broadcastShapes_of_eq hs] at h
    rw [hs]
    exact Option.some.inj h
  · split
    · simp
    · rfl

theorem getElem_zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) (j : List Nat)
    (hj : InBounds j (zipWithImpl f a b r h).shape) :
    (zipWithImpl f a b r h)[j] =
      f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1
          (shape_zipWithImpl f a b r h ▸ hj)))
        (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2
          (shape_zipWithImpl f a b r h ▸ hj))) := by
  have hj' : InBounds j r := shape_zipWithImpl f a b r h ▸ hj
  by_cases hs : a.shape = b.shape
  · have e : zipWithImpl f a b r h = zipWithSameShape f a b hs := by
      unfold zipWithImpl; simp only [hs, ↓reduceDIte]
    have hja : InBounds j a.shape := by
      rw [broadcastShapes_of_eq hs] at h; cases h; rwa [hs]
    have hjb : InBounds j b.shape := hs ▸ hja
    rw [getElem_of_eq e, getElem_congr (a := a) (broadcastIndex_self hja),
      getElem_congr (a := b) (broadcastIndex_self hjb)]
    exact getElem_zipWithSameShape f a b hs j hja
  by_cases hr : r = []
  · have e : zipWithImpl f a b r h = zipWithSameShape f
        (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1)
        (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2) (by simp) := by
      unfold zipWithImpl; simp only [hs, hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithSameShape]
    have hja : InBounds j (a.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).1).shape := by
      simpa using hj'
    have hjb : InBounds j (b.broadcastIfNeeded r (broadcastsTo_of_broadcastShapes h).2).shape := by
      simpa using hj'
    rw [← getElem_broadcastIfNeeded a r _ j hja, ← getElem_broadcastIfNeeded b r _ j hjb]
    rfl
  · have e : zipWithImpl f a b r h = zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1
        (broadcastsTo_of_broadcastShapes h).2 hr := by
      unfold zipWithImpl; simp only [hs, hr, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_zipWithRows]

/-- The code of `zipWith` computes `zipWith`. -/
@[csimp] theorem zipWith_eq_zipWithImpl : @zipWith = @zipWithImpl := by
  funext α β γ _ _ _ f a b r h
  apply NDArray.ext (by rw [shape_zipWithImpl]; rfl)
  intro j _ _
  rw [getElem_zipWithImpl]
  exact getElem_ofFn ..

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape, or returns
`none` if their shapes do not broadcast together. -/
@[expose, specialize] def zipWith? (f : α → β → γ) (a : NDArray α) (b : NDArray β) : Option (NDArray γ) :=
  match h : broadcastShapes a.shape b.shape with
  | some r => some (zipWith f a b r h)
  | none => none

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape. Panics if
their shapes do not broadcast together. -/
@[expose, specialize] def zipWith! (f : α → β → γ) (a : NDArray α) (b : NDArray β) : NDArray γ :=
  match h : broadcastShapes a.shape b.shape with
  | some r => zipWith f a b r h
  | none => panic! s!"shapes {a.shape} and {b.shape} do not broadcast together"

/-- `zipWith` for functions whose result has the type of their arguments: `zipWith` itself
(`zipWithSame_eq`). This is the specification; the code is `zipWithSameImpl`
(`zipWithSame_eq_zipWithSameImpl`). -/
@[expose] noncomputable def zipWithSame (f : α → α → α) (a b : NDArray α) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray α :=
  zipWith f a b r h

/-- `zipWithSame`, writing the result in place in the buffer of an argument that has the shape of
the result, when that buffer is not shared. -/
@[specialize] def zipWithSameImpl (f : α → α → α) (a b : NDArray α) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray α :=
  if hs : a.shape = b.shape then zipWithSameShapeSame f a b hs
  else if hr : r = [] then zipWith f a b r h
  else if har : a.shape = r then
    zipWithIntoLeft f a b r har (broadcastsTo_of_broadcastShapes h).2 hr
  else if hbr : b.shape = r then
    zipWithIntoRight f a b r (broadcastsTo_of_broadcastShapes h).1 hbr hr
  else zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1 (broadcastsTo_of_broadcastShapes h).2 hr

/-- The code of `zipWithSame` computes `zipWithSame`. -/
@[csimp] theorem zipWithSame_eq_zipWithSameImpl : @zipWithSame = @zipWithSameImpl := by
  funext α _ f a b r h
  unfold zipWithSame zipWithSameImpl
  split
  · rename_i hs
    rw [zipWith_eq_zipWithImpl]
    unfold zipWithImpl
    simp only [hs, ↓reduceDIte]
    rfl
  · split
    · rfl
    · rename_i hs hr
      split
      · rename_i har
        apply NDArray.ext (by simp [zipWith])
        intro j h₁ h₂
        rw [getElem_zipWithIntoLeft]
        simp only [zipWith, getElem_ofFn]
        congr 1
        have hj : InBounds j a.shape := by rw [har]; simpa [zipWith] using h₁
        exact getElem_congr (broadcastIndex_self hj) _
      · split
        · rename_i hbr
          apply NDArray.ext (by simp [zipWith])
          intro j h₁ h₂
          rw [getElem_zipWithIntoRight]
          simp only [zipWith, getElem_ofFn]
          congr 1
          have hj : InBounds j b.shape := by rw [hbr]; simpa [zipWith] using h₁
          exact getElem_congr (broadcastIndex_self hj) _
        · apply NDArray.ext (by simp [zipWith])
          intro j h₁ h₂
          rw [getElem_zipWithRows]
          simp only [zipWith, getElem_ofFn]

/-- `zipWith?` for functions whose result has the type of their arguments (`zipWithSame?_eq`), in
place when it can. -/
@[expose, specialize] def zipWithSame? (f : α → α → α) (a b : NDArray α) : Option (NDArray α) :=
  match h : broadcastShapes a.shape b.shape with
  | some r => some (zipWithSame f a b r h)
  | none => none

/-- `zipWith!` for functions whose result has the type of their arguments (`zipWithSame!_eq`), in
place when it can. -/
@[expose, specialize] def zipWithSame! (f : α → α → α) (a b : NDArray α) : NDArray α :=
  match h : broadcastShapes a.shape b.shape with
  | some r => zipWithSame f a b r h
  | none => panic! s!"shapes {a.shape} and {b.shape} do not broadcast together"

/-! ### Arithmetic

The arithmetic operators broadcast their arguments, as in NumPy. A numeral or a scientific literal
denotes a 0-dimensional array, which broadcasts to any shape: `a + 1` adds `1` to every entry. -/

instance {n : Nat} [OfNat α n] : OfNat (NDArray α) n := ⟨scalar (OfNat.ofNat n)⟩

instance [OfScientific α] : OfScientific (NDArray α) := ⟨fun m s e => scalar (OfScientific.ofScientific m s e)⟩

instance [Add α] : Add (NDArray α) := ⟨zipWithSame! (· + ·)⟩
instance [Sub α] : Sub (NDArray α) := ⟨zipWithSame! (· - ·)⟩
instance [Mul α] : Mul (NDArray α) := ⟨zipWithSame! (· * ·)⟩
instance [Div α] : Div (NDArray α) := ⟨zipWithSame! (· / ·)⟩
instance [Mod α] : Mod (NDArray α) := ⟨zipWithSame! (· % ·)⟩
instance [Pow α α] : Pow (NDArray α) (NDArray α) := ⟨zipWithSame! (· ^ ·)⟩
instance [Neg α] : Neg (NDArray α) := ⟨mapSame (- ·)⟩

end NDArray

end Numeric
