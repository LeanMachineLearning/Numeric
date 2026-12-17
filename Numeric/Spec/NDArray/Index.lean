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

* Basic indexing: `index?_eq` (it succeeds when the index resolves), `index?_eq_error` (it fails
  otherwise), `shape_index` and `getElem_index` (the entry at `j` is the entry of `a` at
  `AxisSel.source ops j`), `index!_eq`.
* The assignments `setIndex` and `fillIndex` are specified in two steps. `toArray_setIndex` states
  that they write the entries of the value, in the row-major order of the selection, at the positions
  of the selected entries (`Nat.fold` of `Array.setIfInBounds`); `getElem_setIndex_source` and
  `getElem_setIndex_of_not_mem` then give each entry of the result: an entry inside the selection is
  the corresponding entry of the value, an entry outside it is unchanged.
* `setIndex?`: `setIndex?_isOk_iff` (when it succeeds), `setIndex?_eq_error`, `shape_of_setIndex?`,
  `getElem_setIndex?_source` (the selected entry at `j` is the entry of `v` at `assignSource v.shape j`:
  NumPy's broadcasting of an assigned value, after removing its extra leading axes of length `1`) and
  `getElem_setIndex?_of_not_mem`; `setIndex!_eq`. The same for `fillIndex?` (`getElem_fillIndex?_source`,
  `getElem_fillIndex?_of_not_mem`, `fillIndex?_eq_error`, `fillIndex!_eq`).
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

/-! ### NumPy's assignment broadcasting -/

/-- The entry of a value of shape `s` that NumPy's assignment writes at the multi-index `b` of its
target: `b` padded on the left with zeros to the number of axes of `s` (the extra leading axes of the
value have length `1`), then broadcast to `s` (`broadcastIndex`). -/
@[expose] def assignSource (s : Shape) (b : List Nat) : List Nat :=
  broadcastIndex s (List.replicate (s.length - b.length) 0 ++ b)

theorem stripOnes_eq_replicate_append : (s : Shape) → (n : Nat) →
    s = List.replicate (s.length - (stripOnes s n).length) 1 ++ stripOnes s n
  | [], _ => rfl
  | d :: t, n => by
    unfold stripOnes
    split
    · rename_i hd
      have ih := stripOnes_eq_replicate_append t n
      have hle : (stripOnes t n).length ≤ t.length := by
        have := congrArg List.length ih
        simp only [List.length_append, List.length_replicate] at this
        lia
      rw [hd.1, List.length_cons, show t.length + 1 - (stripOnes t n).length =
        (t.length - (stripOnes t n).length) + 1 by lia, List.replicate_succ, List.cons_append,
        ← ih]
    · simp

theorem stripOnes_of_length_le {s : Shape} {n : Nat} (h : s.length ≤ n) : stripOnes s n = s := by
  cases s with
  | nil => rfl
  | cons d t =>
    unfold stripOnes
    simp only [List.length_cons] at h
    have : ¬ (d = 1 ∧ n < t.length + 1) := fun h' => by lia
    simp only [this, ↓reduceIte]

theorem broadcastIndexAux_nil (j : List Nat) : broadcastIndexAux [] j = [] := by
  cases j <;> rfl

theorem broadcastIndexAux_replicate_append : (m : Nat) → (s : Shape) → (x : List Nat) →
    m ≤ x.length →
    broadcastIndexAux (List.replicate m 1 ++ s) x = List.replicate m 0 ++ broadcastIndexAux s (x.drop m)
  | 0, _, _, _ => rfl
  | m + 1, s, i :: x, h => by
    simp only [List.replicate_succ, List.cons_append, broadcastIndexAux, ↓reduceIte, List.drop_succ_cons,
      List.cons.injEq, true_and]
    exact broadcastIndexAux_replicate_append m s x (by simp at h; lia)
  | m + 1, s, [], h => by simp at h

theorem assignSource_of_length_le {s : Shape} {b : List Nat} (h : s.length ≤ b.length) :
    assignSource s b = broadcastIndex s b := by
  simp [assignSource, show s.length - b.length = 0 by lia]

/-- With the extra leading axes of length `1` removed (`stripOnes`), the entry of the value is the
broadcast entry of the stripped value, after zeros for the removed axes. -/
theorem replicate_append_broadcastIndex_stripOnes (b : List Nat) : (s : Shape) →
    (stripOnes s b.length).length ≤ b.length →
    List.replicate (s.length - (stripOnes s b.length).length) 0 ++
      broadcastIndex (stripOnes s b.length) b = assignSource s b
  | [], _ => by simp [stripOnes, assignSource, broadcastIndex, broadcastIndexAux_nil]
  | d :: t, h => by
    unfold stripOnes at h ⊢
    split
    · rename_i hd
      simp only [hd, and_self, ↓reduceIte] at h
      have ih := replicate_append_broadcastIndex_stripOnes b t h
      have hle : (stripOnes t b.length).length ≤ t.length := by
        have := congrArg List.length (stripOnes_eq_replicate_append t b.length)
        simp only [List.length_append, List.length_replicate] at this
        lia
      rw [List.length_cons, show t.length + 1 - (stripOnes t b.length).length =
        (t.length - (stripOnes t b.length).length) + 1 by lia, List.replicate_succ, List.cons_append,
        ih, hd.1]
      unfold assignSource broadcastIndex
      simp only [List.length_cons, List.length_append, List.length_replicate,
        show t.length + 1 - b.length = (t.length - b.length) + 1 by lia, List.replicate_succ,
        List.cons_append, show t.length - b.length + b.length - t.length = 0 by lia, List.drop_zero]
      rw [show t.length - b.length + b.length + 1 - (t.length + 1) = 0 by lia, List.drop_zero]
      simp [broadcastIndexAux]
    · rename_i hd
      simp only [hd, ↓reduceIte] at h
      simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
      exact (assignSource_of_length_le h).symm

/-- The entry of the value given by `assignSource` is valid. -/
theorem inBounds_assignSource {s r : Shape} {b : List Nat} (hv : BroadcastsTo (stripOnes s r.length) r)
    (hb : InBounds b r) : InBounds (assignSource s b) s := by
  rw [← hb.length_eq] at hv
  rw [← replicate_append_broadcastIndex_stripOnes b s (hb.length_eq ▸ hv.1)]
  conv => rhs; rw [stripOnes_eq_replicate_append s b.length]
  exact inBounds_append (inBounds_replicate_zero _ Nat.one_pos)
    (inBounds_broadcastIndex hv hb)

theorem flatIndex_replicate_append : (m : Nat) → (s : Shape) → (i : List Nat) →
    Shape.flatIndex (List.replicate m 1 ++ s) (List.replicate m 0 ++ i) = Shape.flatIndex s i
  | 0, _, _ => rfl
  | m + 1, s, i => by
    simp only [List.replicate_succ, List.cons_append, Shape.flatIndex_cons_cons, Nat.zero_mul,
      Nat.zero_add]
    exact flatIndex_replicate_append m s i

/-- An entry of a reshaped array is the entry of the array with the same row-major position. -/
theorem getElem_reshape_of_flatIndex_eq (v : NDArray α) (t : Shape) (h : t.size = v.shape.size)
    {x y : List Nat} (hx : InBounds x (v.reshape t h).shape) (hy : InBounds y v.shape)
    (e : Shape.flatIndex t x = Shape.flatIndex v.shape y) : (v.reshape t h)[x] = v[y] := by
  rw [getElem_reshape]
  apply getElem_congr
  rw [e, unflattenIndex_flatIndex hy]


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

/-- `index?` fails exactly when the index does not resolve. -/
theorem index?_eq_error {a : NDArray α} {items : List IndexItem} {e : String}
    (h : resolveIndex items a.shape = .error e) : a.index? items = .error e := by
  unfold index?
  split
  · rename_i ops' h'
    rw [h] at h'
    cases h'
  · rename_i e' h'
    rw [h] at h'
    cases h'
    rfl

/-- `index!` is `index?` when it succeeds. -/
theorem index!_eq {a b : NDArray α} {items : List IndexItem} (h : a.index? items = .ok b) :
    a.index! items = b := by
  unfold index!; rw [h]

/-- `setIndex?` fails when the index does not resolve. -/
theorem setIndex?_eq_error {a : NDArray α} {items : List IndexItem} {v : NDArray α} {e : String}
    (h : resolveIndex items a.shape = .error e) : a.setIndex? items v = .error e := by
  unfold setIndex?
  split
  · rename_i e' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i ops' h'
    rw [h] at h'
    cases h'

/-- `setIndex?` succeeds exactly when the index resolves, the value broadcasts to the selection once
its extra leading axes of length `1` are removed, and the value is 0-dimensional if the index has one
integer per axis. -/
theorem setIndex?_isOk_iff {a : NDArray α} {items : List IndexItem} {ops : List AxisSel}
    {v : NDArray α} (h : resolveIndex items a.shape = .ok ops) :
    (∃ b, a.setIndex? items v = .ok b) ↔ (isFullIntIndex items a.ndim → v.ndim = 0) ∧
      BroadcastsTo (stripOnes v.shape (AxisSel.outShape ops).length) (AxisSel.outShape ops) := by
  constructor
  · rintro ⟨b, hb⟩
    unfold setIndex? at hb
    split at hb
    · rename_i e h'
      rw [h] at h'
      cases h'
    · rename_i ops' h'
      rw [h] at h'
      cases h'
      split at hb
      · cases hb
      · rename_i hc
        split at hb
        · rename_i hv
          refine ⟨fun hf => ?_, hv⟩
          simp only [hf, bne_iff_ne, ne_eq, Bool.true_and, Decidable.not_not] at hc
          exact hc
        · cases hb
  · rintro ⟨hfull, hv⟩
    exact ⟨_, setIndex?_eq h hfull hv⟩

/-- A value reshaped by `stripOnes`, at a multi-index broadcast to the target `t`: the entry of the
value at `assignSource`. -/
theorem getElem_reshape_stripOnes (v : NDArray α) {t : Shape}
    (hv : BroadcastsTo (stripOnes v.shape t.length) t) {j : List Nat} (hj : InBounds j t) :
    (v.reshape (stripOnes v.shape t.length) (size_stripOnes _ _))[broadcastIndex
        (stripOnes v.shape t.length) j]'(by rw [shape_reshape]; exact inBounds_broadcastIndex hv hj) =
      v[assignSource v.shape j]'(inBounds_assignSource hv hj) := by
  have hlen := hj.length_eq
  apply getElem_reshape_of_flatIndex_eq
  rw [← hlen] at hv ⊢
  rw [← replicate_append_broadcastIndex_stripOnes j v.shape (by have := hv.1; lia)]
  have hs := stripOnes_eq_replicate_append v.shape j.length
  generalize stripOnes v.shape j.length = s' at hs ⊢
  generalize v.shape.length - s'.length = m at hs ⊢
  rw [hs, flatIndex_replicate_append]

/-- `setIndex?` keeps the shape of the array. -/
theorem shape_of_setIndex? {a b v : NDArray α} {items : List IndexItem}
    (h : a.setIndex? items v = .ok b) : b.shape = a.shape := by
  unfold setIndex? at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h; exact shape_setIndex _ _ _ _ _
      · cases h

/-- The entries of `a[items] = v` inside the selection: the entry selected at `j` (`AxisSel.source`)
is the entry of `v` at `assignSource v.shape j`, NumPy's broadcasting of `v` to the selection after
removing its extra leading axes of length `1`. -/
theorem getElem_setIndex?_source {a b v : NDArray α} {items : List IndexItem} {ops : List AxisSel}
    (hres : resolveIndex items a.shape = .ok ops) (h : a.setIndex? items v = .ok b)
    (j : List Nat) (hj : InBounds j (AxisSel.outShape ops)) :
    b[AxisSel.source ops j]'(by
        rw [shape_of_setIndex? h]; exact AxisSel.inBounds_source (resolveIndex_valid hres) hj) =
      v[assignSource v.shape j]'(inBounds_assignSource ((setIndex?_isOk_iff hres).1 ⟨b, h⟩).2 hj) := by
  obtain ⟨hfull, hv⟩ := (setIndex?_isOk_iff hres).1 ⟨b, h⟩
  rw [setIndex?_eq hres hfull hv] at h
  cases h
  rw [getElem_setIndex_source _ _ _ _ _ (resolveIndex_injective hres) j hj]
  exact getElem_reshape_stripOnes v hv hj

/-- The entries of `a[items] = v` outside the selection are unchanged. -/
theorem getElem_setIndex?_of_not_mem {a b v : NDArray α} {items : List IndexItem}
    {ops : List AxisSel} (hres : resolveIndex items a.shape = .ok ops)
    (h : a.setIndex? items v = .ok b) (i : List Nat) (hi : InBounds i b.shape)
    (hns : ∀ j, InBounds j (AxisSel.outShape ops) → AxisSel.source ops j ≠ i) :
    b[i] = a[i]'(by rwa [shape_of_setIndex? h] at hi) := by
  obtain ⟨hfull, hv⟩ := (setIndex?_isOk_iff hres).1 ⟨b, h⟩
  rw [setIndex?_eq hres hfull hv] at h
  cases h
  exact getElem_setIndex_of_not_mem _ _ _ _ _ _ hi hns

/-- The entries of `a[items] = x` inside the selection are `x`. -/
theorem getElem_fillIndex?_source {a b : NDArray α} {items : List IndexItem} {ops : List AxisSel}
    {x : α} (hres : resolveIndex items a.shape = .ok ops) (h : a.fillIndex? items x = .ok b)
    (j : List Nat) (hj : InBounds j (AxisSel.outShape ops)) :
    b[AxisSel.source ops j]'(by
        rw [fillIndex?_eq hres] at h; cases h
        rw [shape_fillIndex]; exact AxisSel.inBounds_source (resolveIndex_valid hres) hj) = x := by
  rw [fillIndex?_eq hres] at h
  cases h
  exact getElem_fillIndex_source _ _ _ _ (resolveIndex_injective hres) j hj

/-- The entries of `a[items] = x` outside the selection are unchanged. -/
theorem getElem_fillIndex?_of_not_mem {a b : NDArray α} {items : List IndexItem}
    {ops : List AxisSel} {x : α} (hres : resolveIndex items a.shape = .ok ops)
    (h : a.fillIndex? items x = .ok b) (i : List Nat) (hi : InBounds i b.shape)
    (hns : ∀ j, InBounds j (AxisSel.outShape ops) → AxisSel.source ops j ≠ i) :
    b[i] = a[i]'(by rw [fillIndex?_eq hres] at h; cases h; simpa using hi) := by
  rw [fillIndex?_eq hres] at h
  cases h
  exact getElem_fillIndex_of_not_mem _ _ _ _ _ hi hns

/-- `setIndex!` is `setIndex?` when it succeeds. -/
theorem setIndex!_eq {a b : NDArray α} {items : List IndexItem} {v : NDArray α}
    (h : a.setIndex? items v = .ok b) : a.setIndex! items v = b := by
  unfold setIndex!; rw [h]

/-- `fillIndex?` fails exactly when the index does not resolve. -/
theorem fillIndex?_eq_error {a : NDArray α} {items : List IndexItem} {x : α} {e : String}
    (h : resolveIndex items a.shape = .error e) : a.fillIndex? items x = .error e := by
  unfold fillIndex?
  split
  · rename_i e' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i ops' h'
    rw [h] at h'
    cases h'

/-- `fillIndex!` is `fillIndex?` when it succeeds. -/
theorem fillIndex!_eq {a b : NDArray α} {items : List IndexItem} {x : α}
    (h : a.fillIndex? items x = .ok b) : a.fillIndex! items x = b := by
  unfold fillIndex!; rw [h]

end NDArray

end Numeric
