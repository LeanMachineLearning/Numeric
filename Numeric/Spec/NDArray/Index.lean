/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Index
import all Numeric.NDArray.Index
public import Numeric.Spec.NDArray.Manipulation
public import Numeric.Spec.NDArray.Affine
public import Numeric.Spec.NDArray.Broadcast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Index`

The theorems about the definitions of `Numeric.NDArray.Index`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Index`.

The assignments `setIndex` and `fillIndex` are specified in two steps. `toArray_setIndex` states that
they write the entries of the value, in the row-major order of the selection, at the positions of the
selected entries (`Nat.fold` of `Array.setIfInBounds`); `getElem_setIndex_source` and
`getElem_setIndex_of_not_mem` then give each entry of the result: an entry inside the selection is
the corresponding entry of the value, an entry outside it is unchanged.
-/

public section


universe u v w

namespace Numeric

open Shape

/-! ### Folds of writes -/

section Fold

variable {β : Type u}

@[simp] theorem size_fold_setIfInBounds : ∀ (N : Nat) (P : (k : Nat) → k < N → Nat)
    (V : (k : Nat) → k < N → β) (xs : Array β),
    (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs).size = xs.size
  | 0, _, _, _ => by simp
  | N + 1, P, V, xs => by
    rw [Nat.fold_succ, Array.size_setIfInBounds]
    exact size_fold_setIfInBounds N (fun k hk => P k (by lia)) (fun k hk => V k (by lia)) xs

/-- A position that no write reaches keeps its entry. -/
theorem getElem_fold_setIfInBounds_of_forall_ne : ∀ (N : Nat) (P : (k : Nat) → k < N → Nat)
    (V : (k : Nat) → k < N → β) (xs : Array β) (x : Nat)
    (hx : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs).size),
    (∀ k (hk : k < N), P k hk ≠ x) →
    (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs)[x] =
      xs[x]'(by simpa using hx)
  | 0, _, _, _, _, _, _ => by simp
  | N + 1, P, V, xs, x, hx, hne => by
    have hx' : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k (by lia)) (V k (by lia)))
        xs).size := by simpa using hx
    simp only [Nat.fold_succ]
    rw [Array.getElem_setIfInBounds hx']
    simp only [hne N (by lia), ↓reduceIte]
    exact getElem_fold_setIfInBounds_of_forall_ne N (fun k hk => P k (by lia))
      (fun k hk => V k (by lia)) xs x hx' fun k hk => hne k (by lia)

/-- A position keeps the last entry written to it. -/
theorem getElem_fold_setIfInBounds_of_last : ∀ (N : Nat) (P : (k : Nat) → k < N → Nat)
    (V : (k : Nat) → k < N → β) (xs : Array β) (x : Nat)
    (hx : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs).size)
    (k : Nat) (hk : k < N), P k hk = x → (∀ k' (hk' : k' < N), k < k' → P k' hk' ≠ x) →
    (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs)[x] = V k hk
  | 0, _, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | N + 1, P, V, xs, x, hx, k, hk, hpk, hlast => by
    have hx' : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k (by lia)) (V k (by lia)))
        xs).size := by simpa using hx
    simp only [Nat.fold_succ]
    rw [Array.getElem_setIfInBounds hx']
    by_cases hkN : k = N
    · subst hkN
      simp only [hpk, ↓reduceIte]
    · have hne : P N (by lia) ≠ x := hlast N (by lia) (by lia)
      simp only [hne, ↓reduceIte]
      exact getElem_fold_setIfInBounds_of_last N (fun k hk => P k (by lia))
        (fun k hk => V k (by lia)) xs x hx' k (by lia) hpk
        fun k' hk' hkk' => hlast k' (by lia) hkk'

end Fold

/-- A fold over `Q` rows of `L` entries is a fold over the `Q * L` entries, in the order of
`q * L + l`. -/
theorem fold_rows {γ : Type v} : ∀ (Q L : Nat) (g : (q : Nat) → q < Q → (l : Nat) → l < L → γ → γ)
    (init : γ),
    Nat.fold Q (fun q hq acc => Nat.fold L (fun l hl acc => g q hq l hl acc) acc) init =
      Nat.fold (Q * L) (fun k hk acc => g (k / L) (Storage.div_lt_of_lt_mul' hk) (k % L)
        (Storage.mod_lt_of_lt_mul' hk) acc) init
  | 0, L, g, init => by rw [Nat.fold_congr (Nat.zero_mul L)]; simp
  | Q + 1, L, g, init => by
    rw [Nat.fold_succ, fold_rows Q L (fun q hq => g q (by lia)) init,
      Nat.fold_congr (Nat.succ_mul Q L), Nat.fold_add]
    congr 1
    funext l hl acc
    have e1 : (Q * L + l) / L = Q := div_of_mul_add hl
    have e2 : (Q * L + l) % L = l := mod_of_mul_add hl
    have key : ∀ (q q' : Nat) (hq : q < Q + 1) (hq' : q' < Q + 1) (r r' : Nat) (hr : r < L)
        (hr' : r' < L), q = q' → r = r' → g q hq r hr acc = g q' hq' r' hr' acc := by
      intro q q' hq hq' r r' hr hr' h₁ h₂
      subst h₁ h₂
      rfl
    exact key _ _ _ _ _ _ _ _ e1.symm e2.symm

/-- A map that commutes with the steps of a fold commutes with the fold. -/
theorem map_fold {γ : Type v} {δ : Type w} (φ : γ → δ) : ∀ (N : Nat)
    (f : (k : Nat) → k < N → γ → γ) (f' : (k : Nat) → k < N → δ → δ),
    (∀ k hk c, φ (f k hk c) = f' k hk (φ c)) → ∀ init, φ (Nat.fold N f init) = Nat.fold N f' (φ init)
  | 0, _, _, _, _ => by simp
  | N + 1, f, f', h, init => by
    rw [Nat.fold_succ, Nat.fold_succ, h,
      map_fold φ N (fun k hk => f k (by lia)) (fun k hk => f' k (by lia)) (fun k hk c => h k (by lia) c)]

namespace Storage

variable {α : Type u} [Storage α]

/-- `scatterRows` writes `val` at the positions `pos` in the order of the rows, then of the entries
of each row. -/
theorem toArray_scatterRows {β : Type v} (Q L : Nat) (row : (q : Nat) → q < Q → β)
    (pos : β → (l : Nat) → l < L → Nat) (val : β → (l : Nat) → l < L → α) (b : Buf α)
    (hpos : ∀ q hq l hl, pos (row q hq) l hl < size b) :
    toArray (scatterRows Q L row pos val b hpos) =
      Nat.fold (Q * L) (fun k hk acc =>
        acc.setIfInBounds (pos (row (k / L) (div_lt_of_lt_mul' hk)) (k % L) (mod_lt_of_lt_mul' hk))
          (val (row (k / L) (div_lt_of_lt_mul' hk)) (k % L) (mod_lt_of_lt_mul' hk))) (toArray b) := by
  unfold scatterRows scatterRowsAux
  simp only [ufold_eq_fold]
  rw [fold_rows Q L (fun q hq l hl (c : {c : Buf α // size c = size b}) =>
    ⟨set c.1 (pos (row q hq) l hl) (val (row q hq) l hl) (by rw [c.2]; exact hpos q hq l hl),
      by rw [size_set, c.2]⟩)]
  refine map_fold (fun c : {c : Buf α // size c = size b} => toArray c.1) _ _ _ ?_ _
  intro k hk c
  simp only [toArray_set, Array.setIfInBounds_def]
  split
  · rfl
  · rename_i hn
    exact absurd (by rw [← size_eq, c.2]; exact hpos _ _ _ _) hn

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape) :
    (a.index ops h).shape = AxisSel.outShape ops := by
  simp [index]

@[simp] theorem getElem_index (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (j : List Nat) (hj : InBounds j (a.index ops h).shape) :
    (a.index ops h)[j] = a[AxisSel.source ops j]'(AxisSel.inBounds_source h (by simpa using hj)) :=
  getElem_gatherCert ..

/-- `index?` succeeds on an index that resolves. -/
theorem index?_eq {a : NDArray α} {items : List IndexItem} {ops : List AxisSel}
    (h : resolveIndex items a.shape = .ok ops) :
    a.index? items = .ok (a.index ops (resolveIndex_valid h)) := by
  unfold index?
  split
  · rename_i ops' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i e h'
    rw [h] at h'
    cases h'

/-! ### Assignment -/

end NDArray

/-- The multi-index of `t ≠ []` at the row-major position `k` splits into the multi-index of its row
in `t.dropLast` and its position along the last axis. -/
theorem unflattenIndex_eq_dropLast_append {t : Shape} (ht : t ≠ []) {k : Nat} (hk : k < Shape.size t) :
    unflattenIndex t k = unflattenIndex t.dropLast (k / t.getLast ht) ++ [k % t.getLast ht] := by
  have hj := inBounds_unflattenIndex hk
  obtain ⟨hq, hl⟩ := NDArray.flatIndex_div_mod_getLast ht hj
  obtain ⟨hj1, -, hj3⟩ := inBounds_dropLast_append ht hj
  rw [flatIndex_unflattenIndex hk] at hq hl
  rw [hq, hl, unflattenIndex_flatIndex hj1]
  exact hj3

/-- The selected positions are distinct: every range with more than one position has a nonzero
step. `resolveIndex` only produces such indices (`resolveIndex_injective`). -/
@[expose] def AxisSel.Injective : List AxisSel → Prop
  | [] => True
  | .range _ step len :: ops => (step ≠ 0 ∨ len ≤ 1) ∧ Injective ops
  | _ :: ops => Injective ops

theorem AxisSel.source_injective : {ops : List AxisSel} → {s : Shape} → Valid ops s → Injective ops →
    {j j' : List Nat} → InBounds j (outShape ops) → InBounds j' (outShape ops) →
    source ops j = source ops j' → j = j'
  | [], [], _, _, j, j', hj, hj', _ => by
    have h1 := hj.length_eq
    have h2 := hj'.length_eq
    simp only [outShape, List.length_nil, List.length_eq_zero_iff] at h1 h2
    rw [h1, h2]
  | .index _ :: ops, _ :: s, hv, hi, _, _, hj, hj', e => by
    simp only [source, List.cons.injEq] at e
    exact source_injective (ops := ops) (s := s) hv.2 hi hj hj' e.2
  | .range start step len :: ops, n :: s, hv, hi, x :: js, x' :: js', hj, hj', e => by
    simp only [source, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hx := (hv.1 x hj.1).1
    have hx' := (hv.1 x' hj'.1).1
    have e3 : (x : Int) * step = (x' : Int) * step := by
      have := congrArg (fun m : Nat => (m : Int)) e1
      simp only [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hx'] at this
      lia
    have hxx : x = x' := by
      rcases hi.1 with h0 | h1
      · exact Int.ofNat_inj.1 (Int.eq_of_mul_eq_mul_right h0 e3)
      · have := hj.1; have := hj'.1; lia
    rw [hxx, source_injective (ops := ops) (s := s) hv.2 hi.2 hj.2 hj'.2 e2]
  | .newaxis :: ops, s, hv, hi, x :: js, x' :: js', hj, hj', e => by
    simp only [source] at e
    have hx := hj.1
    have hx' := hj'.1
    rw [source_injective (ops := ops) (s := s) hv hi hj.2 hj'.2 e]
    simp only [List.cons.injEq, and_true]
    lia
  | [], _ :: _, hv, _, _, _, _, _, _ => by simp [Valid] at hv
  | .index _ :: _, [], hv, _, _, _, _, _, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, [], hv, _, _, _, _, _, _ => by simp [Valid] at hv
  | .range _ _ _ :: _, _ :: _, _, _, [], _, hj, _, _ => by simp [outShape] at hj
  | .range _ _ _ :: _, _ :: _, _, _, _ :: _, [], _, hj', _ => by simp [outShape] at hj'
  | .newaxis :: _, _, _, _, [], _, hj, _, _ => by simp [outShape] at hj
  | .newaxis :: _, _, _, _, _ :: _, [], _, hj', _ => by simp [outShape] at hj'

theorem Slice.normalize_step_ne_zero {sl : Slice} {n : Nat} {start step : Int} {len : Nat}
    (h : sl.normalize n = some (start, step, len)) : step ≠ 0 := by
  unfold Slice.normalize at h
  generalize sl.step.getD 1 = st at h
  by_cases h0 : st = 0
  · simp only [h0, ↓reduceIte] at h; cases h
  · simp only [h0, ↓reduceIte] at h
    by_cases hneg : st < 0
    · simp only [hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]; exact h0
    · simp only [hneg, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2.1]; exact h0

theorem resolveItems_injective {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveItems items s = .ok ops) : AxisSel.Injective ops := by
  induction items generalizing s ops with
  | nil =>
    induction s generalizing ops with
    | nil => simp [resolveItems] at h; cases h; trivial
    | cons n s ih =>
      simp only [resolveItems] at h
      cases hr : resolveItems [] s with
      | error e => simp [hr, Except.map] at h
      | ok rest =>
        simp only [hr, Except.map, Except.ok.injEq] at h
        subst h
        exact ⟨Or.inl (by decide), ih hr⟩
  | cons it items ih =>
    cases it with
    | newaxis =>
      simp only [resolveItems] at h
      cases hr : resolveItems items s with
      | error e => simp [hr, Except.map] at h
      | ok rest =>
        simp only [hr, Except.map, Except.ok.injEq] at h
        subst h
        show AxisSel.Injective rest
        exact ih hr
    | ellipsis => cases s <;> simp [resolveItems] at h
    | int i =>
      cases s with
      | nil => simp [resolveItems] at h
      | cons n s =>
        simp only [resolveItems] at h
        split at h
        · cases hr : resolveItems items s with
          | error e => simp [hr, Except.map] at h
          | ok rest =>
            simp only [hr, Except.map, Except.ok.injEq] at h
            subst h
            show AxisSel.Injective rest
            exact ih hr
        · cases h
    | slice sl =>
      cases s with
      | nil => simp [resolveItems] at h
      | cons n s =>
        simp only [resolveItems] at h
        split at h
        · cases h
        · rename_i start step len hsl
          cases hr : resolveItems items s with
          | error e => simp [hr, Except.map] at h
          | ok rest =>
            simp only [hr, Except.map, Except.ok.injEq] at h
            subst h
            exact ⟨Or.inl (Slice.normalize_step_ne_zero hsl), ih hr⟩

/-- A resolved index selects distinct positions. -/
theorem resolveIndex_injective {items : List IndexItem} {s : Shape} {ops : List AxisSel}
    (h : resolveIndex items s = .ok ops) : AxisSel.Injective ops := by
  simp only [resolveIndex, bind, Except.bind] at h
  split at h
  · cases h
  · exact resolveItems_injective h

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_setFlat (a : NDArray α) (k : Nat) (x : α) (hk : k < a.shape.size) :
    (a.setFlat k x hk).shape = a.shape := by rfl

@[simp] theorem shape_scatterIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops ≠ []) {γ : Type v}
    (vrow : (q : Nat) → q < Shape.size (AxisSel.outShape ops).dropLast → γ)
    (val : γ → (l : Nat) → l < (AxisSel.outShape ops).getLast ht → α) :
    (a.scatterIndex ops h ht vrow val).shape = a.shape := by rfl

@[simp] theorem shape_setIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndex ops h v hv).shape = a.shape := by
  unfold setIndex
  split <;> rfl

@[simp] theorem shape_fillIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) : (a.fillIndex ops h x).shape = a.shape := by
  unfold fillIndex
  split <;> rfl

/-- The position, in `a`, of entry `l` of row `q` of the selection of a resolved index. -/
theorem affineRowOf_at_index {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (ht : AxisSel.outShape ops ≠ []) {k : Nat} (hk : k < Shape.size (AxisSel.outShape ops)) (ht' hst hlen hq) :
    (affineRowOf a (AxisSel.outShape ops) (AxisSel.affine ops (cstrides a.shape)).1
      (AxisSel.affine ops (cstrides a.shape)).2 (index_affineValid h) (AxisSel.outShape ops).dropLast
      ((AxisSel.outShape ops).getLast ht) (AxisSel.affine ops (cstrides a.shape)).2.dropLast
      ((AxisSel.affine ops (cstrides a.shape)).2.getLast?.getD 0) ht' hst hlen
      (k / (AxisSel.outShape ops).getLast ht) hq).1.at (k % (AxisSel.outShape ops).getLast ht) =
      flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)) := by
  have hL : 0 < (AxisSel.outShape ops).getLast ht := by
    rw [size_eq_size_dropLast_mul ht] at hk
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.mul_zero] at hk; exact Nat.not_lt_zero _ hk)
  have hl := Nat.mod_lt k hL
  have hb := (index_affineValid h).row ht' hst hlen hq hl
  have h0 := (index_affineValid h).row ht' hst hlen hq hL
  simp only [affineRowOf]
  rw [RowPos.at_ofInt, rowPosNat_eq (by simp at h0; lia) hb.1]
  have e := affineRowPos_eq (t' := (AxisSel.outShape ops).dropLast)
    (o := (AxisSel.affine ops (cstrides a.shape)).1)
    (st' := (AxisSel.affine ops (cstrides a.shape)).2.dropLast)
    (sL := (AxisSel.affine ops (cstrides a.shape)).2.getLast?.getD 0)
    (q := k / (AxisSel.outShape ops).getLast ht) (l := k % (AxisSel.outShape ops).getLast ht) hlen
  unfold affineRowPos at e
  rw [e, ← hst, ← unflattenIndex_eq_dropLast_append ht hk,
    ← index_cert h _ (inBounds_unflattenIndex hk), Int.toNat_natCast]

/-- `setIndex` writes the entries of `v`, broadcast to the selection, at the selected positions of
`a`, in the row-major order of the selection. -/
theorem toArray_setIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) :
    (a.setIndex ops h v hv).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          (v.toArray[flatIndex v.shape (broadcastIndex v.shape (unflattenIndex (AxisSel.outShape ops) k))]'(by
            rw [size_toArray]
            exact flatIndex_lt (inBounds_broadcastIndex hv (inBounds_unflattenIndex hk)))))
        a.toArray := by
  unfold setIndex
  split
  · rename_i ht
    have h1 : Shape.size (AxisSel.outShape ops) = 1 := by rw [ht]; rfl
    rw [Nat.fold_congr h1]
    simp only [Nat.fold_succ, Nat.fold_zero]
    have hu : unflattenIndex (AxisSel.outShape ops) 0 = [] := by rw [ht]; rfl
    have hpos := index_cert h [] (by rw [ht]; trivial)
    simp only [dot_nil_left, Int.add_zero] at hpos
    have hp : flatIndex a.shape (AxisSel.source ops []) = (AxisSel.affine ops (cstrides a.shape)).1.toNat := by
      lia
    have hlt := index_pos_lt h ht
    simp only [toArray, setFlat, Storage.toArray_set, Storage.get_eq', hu, hp,
      Array.setIfInBounds_def, ← Storage.size_eq, a.size_buf, hlt, ↓reduceDIte]
    congr 1
    simp [broadcastIndex, broadcastIndexAux]
  · rename_i ht
    simp only [toArray, scatterIndex, Storage.toArray_scatterRows]
    rw [Nat.fold_congr (size_eq_size_dropLast_mul ht)]
    congr 1
    funext k hk acc
    have hk' : k < Shape.size (AxisSel.outShape ops) := by
      rw [size_eq_size_dropLast_mul ht]; exact hk
    rw [affineRowOf_at_index h ht hk']
    congr 1
    simp only [Storage.get_eq']
    congr 1
    rw [bcastPos_bcastRowBase hv.1 ht, ← unflattenIndex_eq_dropLast_append ht hk']

/-- `fillIndex` writes `x` at the selected positions of `a`. -/
theorem toArray_fillIndex (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) :
    (a.fillIndex ops h x).toArray =
      Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k _ acc =>
        acc.setIfInBounds (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k)))
          x) a.toArray := by
  unfold fillIndex
  split
  · rename_i ht
    have h1 : Shape.size (AxisSel.outShape ops) = 1 := by rw [ht]; rfl
    rw [Nat.fold_congr h1]
    simp only [Nat.fold_succ, Nat.fold_zero]
    have hu : unflattenIndex (AxisSel.outShape ops) 0 = [] := by rw [ht]; rfl
    have hpos := index_cert h [] (by rw [ht]; trivial)
    simp only [dot_nil_left, Int.add_zero] at hpos
    have hp : flatIndex a.shape (AxisSel.source ops []) = (AxisSel.affine ops (cstrides a.shape)).1.toNat := by
      lia
    have hlt := index_pos_lt h ht
    simp only [toArray, setFlat, Storage.toArray_set, hu, hp,
      Array.setIfInBounds_def, ← Storage.size_eq, a.size_buf, hlt, ↓reduceDIte]
  · rename_i ht
    simp only [toArray, scatterIndex, Storage.toArray_scatterRows]
    rw [Nat.fold_congr (size_eq_size_dropLast_mul ht)]
    congr 1
    funext k hk acc
    have hk' : k < Shape.size (AxisSel.outShape ops) := by
      rw [size_eq_size_dropLast_mul ht]; exact hk
    rw [affineRowOf_at_index h ht hk']

/-- After writing `V k` at the selected position of the `k`-th entry of the selection, in order, the
entry at the selected position of `j` is `V` of the position of `j`: the selected positions are
distinct. -/
theorem getElem_fold_source {a : NDArray α} {ops : List AxisSel} (h : AxisSel.Valid ops a.shape)
    (hi : AxisSel.Injective ops) (V : (k : Nat) → k < Shape.size (AxisSel.outShape ops) → α)
    {j : List Nat} (hj : InBounds j (AxisSel.outShape ops))
    (hx : flatIndex a.shape (AxisSel.source ops j) < (Nat.fold (Shape.size (AxisSel.outShape ops))
      (fun k hk acc => acc.setIfInBounds
        (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k))) (V k hk))
      a.toArray).size) :
    (Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc => acc.setIfInBounds
        (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k))) (V k hk))
      a.toArray)[flatIndex a.shape (AxisSel.source ops j)] =
      V (flatIndex (AxisSel.outShape ops) j) (flatIndex_lt hj) := by
  apply getElem_fold_setIfInBounds_of_last
  · rw [unflattenIndex_flatIndex hj]
  · intro k' hk' _ e
    have hu := inBounds_unflattenIndex hk'
    have e1 := flatIndex_injective (AxisSel.inBounds_source h hu) (AxisSel.inBounds_source h hj) e
    have e2 := AxisSel.source_injective h hi hu hj e1
    have : k' = flatIndex (AxisSel.outShape ops) j := by
      rw [← e2, flatIndex_unflattenIndex hk']
    lia

/-- After writing at the selected positions, an entry outside the selection is unchanged. -/
theorem getElem_fold_source_of_not_mem {a : NDArray α} {ops : List AxisSel}
    (h : AxisSel.Valid ops a.shape) (V : (k : Nat) → k < Shape.size (AxisSel.outShape ops) → α)
    {i : List Nat} (hi : InBounds i a.shape)
    (hns : ∀ j, InBounds j (AxisSel.outShape ops) → AxisSel.source ops j ≠ i)
    (hx : flatIndex a.shape i < (Nat.fold (Shape.size (AxisSel.outShape ops))
      (fun k hk acc => acc.setIfInBounds
        (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k))) (V k hk))
      a.toArray).size) :
    (Nat.fold (Shape.size (AxisSel.outShape ops)) (fun k hk acc => acc.setIfInBounds
        (flatIndex a.shape (AxisSel.source ops (unflattenIndex (AxisSel.outShape ops) k))) (V k hk))
      a.toArray)[flatIndex a.shape i] = a.toArray[flatIndex a.shape i]'(flatIndex_lt_size_toArray hi) := by
  apply getElem_fold_setIfInBounds_of_forall_ne
  intro k hk e
  have hu := inBounds_unflattenIndex hk
  exact hns _ hu (flatIndex_injective (AxisSel.inBounds_source h hu) hi e)

/-- An entry inside the selection of `setIndex` is the corresponding entry of the value. -/
theorem getElem_setIndex_source (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops)) (hi : AxisSel.Injective ops)
    (j : List Nat) (hj : InBounds j (AxisSel.outShape ops)) :
    (a.setIndex ops h v hv)[AxisSel.source ops j]'(by simpa using AxisSel.inBounds_source h hj) =
      v[broadcastIndex v.shape j]'(inBounds_broadcastIndex hv hj) := by
  rw [getElem_eq_toArray, getElem_eq_toArray, _root_.getElem_congr_coll (toArray_setIndex ..)]
  simp only [shape_setIndex]
  rw [getElem_fold_source h hi _ hj]
  exact _root_.getElem_congr_idx (by rw [unflattenIndex_flatIndex hj])

/-- An entry outside the selection of `setIndex` is unchanged. -/
theorem getElem_setIndex_of_not_mem (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (v : NDArray α) (hv : BroadcastsTo v.shape (AxisSel.outShape ops))
    (i : List Nat) (hi : InBounds i (a.setIndex ops h v hv).shape)
    (hns : ∀ j, InBounds j (AxisSel.outShape ops) → AxisSel.source ops j ≠ i) :
    (a.setIndex ops h v hv)[i] = a[i]'(by simpa using hi) := by
  have hi' : InBounds i a.shape := by simpa using hi
  rw [getElem_eq_toArray, getElem_eq_toArray, _root_.getElem_congr_coll (toArray_setIndex ..)]
  simp only [shape_setIndex]
  exact getElem_fold_source_of_not_mem h _ hi' hns _

/-- An entry inside the selection of `fillIndex` is the scalar. -/
theorem getElem_fillIndex_source (a : NDArray α) (ops : List AxisSel) (h : AxisSel.Valid ops a.shape)
    (x : α) (hi : AxisSel.Injective ops) (j : List Nat) (hj : InBounds j (AxisSel.outShape ops)) :
    (a.fillIndex ops h x)[AxisSel.source ops j]'(by simpa using AxisSel.inBounds_source h hj) = x := by
  rw [getElem_eq_toArray, _root_.getElem_congr_coll (toArray_fillIndex ..)]
  simp only [shape_fillIndex]
  exact getElem_fold_source h hi (fun _ _ => x) hj _

/-- An entry outside the selection of `fillIndex` is unchanged. -/
theorem getElem_fillIndex_of_not_mem (a : NDArray α) (ops : List AxisSel)
    (h : AxisSel.Valid ops a.shape) (x : α) (i : List Nat) (hi : InBounds i (a.fillIndex ops h x).shape)
    (hns : ∀ j, InBounds j (AxisSel.outShape ops) → AxisSel.source ops j ≠ i) :
    (a.fillIndex ops h x)[i] = a[i]'(by simpa using hi) := by
  have hi' : InBounds i a.shape := by simpa using hi
  rw [getElem_eq_toArray, getElem_eq_toArray, _root_.getElem_congr_coll (toArray_fillIndex ..)]
  simp only [shape_fillIndex]
  exact getElem_fold_source_of_not_mem h (fun _ _ => x) hi' hns _

/-- `setIndex?` succeeds on an index that resolves, with a value that broadcasts to the selection
once its extra leading axes of length `1` are removed, and that is 0-dimensional if the index selects
a single entry with one integer per axis. -/
theorem setIndex?_eq {a : NDArray α} {items : List IndexItem} {ops : List AxisSel} {v : NDArray α}
    (h : resolveIndex items a.shape = .ok ops) (hfull : isFullIntIndex items a.ndim → v.ndim = 0)
    (hv : BroadcastsTo (stripOnes v.shape (AxisSel.outShape ops).length) (AxisSel.outShape ops)) :
    a.setIndex? items v = .ok (a.setIndex ops (resolveIndex_valid h)
      (v.reshape (stripOnes v.shape (AxisSel.outShape ops).length) (size_stripOnes _ _))
      (by rw [shape_reshape]; exact hv)) := by
  unfold setIndex?
  split
  · rename_i e h'
    rw [h] at h'
    cases h'
  · rename_i ops' h'
    rw [h] at h'
    cases h'
    have hc : (isFullIntIndex items a.ndim && v.ndim != 0) = false := by
      cases hf : isFullIntIndex items a.ndim
      · rfl
      · simp [hfull hf]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hv, ↓reduceDIte]

/-- `fillIndex?` succeeds on an index that resolves. -/
theorem fillIndex?_eq {a : NDArray α} {items : List IndexItem} {ops : List AxisSel} {x : α}
    (h : resolveIndex items a.shape = .ok ops) :
    a.fillIndex? items x = .ok (a.fillIndex ops (resolveIndex_valid h) x) := by
  unfold fillIndex?
  split
  · rename_i e h'
    rw [h] at h'
    cases h'
  · rename_i ops' h'
    rw [h] at h'
    cases h'
    rfl

end NDArray

end Numeric
