/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Assign
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Assign
import all Numeric.NDArray.Basic
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Assign`

## `put` and `place`

* `putPosition_lt`: the positions of `put` lie in the array; `isSome_putPosition_iff`: they are
  rejected only in the mode `raise`, outside `[-n, n)`.
* `writeCyclic_append`: the writes of `put` and `place` happen in order;
  `getElem_writeCyclic_of_last`: the last write to a position wins;
  `getElem_writeCyclic_of_not_mem`: the other entries are unchanged.
* `put?`: `isSome_put?_iff` (when it succeeds), `shape_of_put?`, and the entries: the entry at a
  row-major position designated by the indices is the value of the last index `r` that designates it,
  `v` taken cyclically (`getElem_put?_of_last`); the others are unchanged (`getElem_put?_of_not_mem`).
* `place?`: `isSome_place?_iff`, `shape_of_place?`, and `getElem_of_place?`: where the mask is true,
  the `c`-th value cyclically, `c` the number of earlier true entries; elsewhere the entry of `a`.
* `put?_eq`, `place?_eq`: `put?` and `place?` are `writeCyclic` at their positions.

## `ix_`

* `isSome_ix?_iff`: `ix_` succeeds exactly when every argument is 1-dimensional;
  `ix?_eq_some_iff`: its `k`-th result is `ixOne` of its `k`-th argument.
* `ixOne_of_ne_bool`: for an array `x` of length `n` of another data type than `bool`, an array of
  the same data type, of shape `ixShape m k n` (`n` on the axis `k`, `1` elsewhere), whose entry with
  `i` on the axis `k` is `x[[i]]` (`getElem_reshape_ixShape`).
* `ixOne_bool`: for a Boolean array, the same with the positions of its true entries
  (`truePositions`, `mem_truePositions`, `pairwise_truePositions`), as an `int64` array.
-/

public section

universe u v

namespace Numeric

theorem putPosition_lt {mode : PutMode} {n : Nat} (hn : 0 < n) {i : Int} {p : Nat}
    (h : putPosition mode n i = some p) : p < n := by
  cases mode with
  | raise =>
    simp only [putPosition] at h
    split at h
    · cases h; split <;> lia
    · cases h
  | wrap =>
    simp only [putPosition, Option.some.injEq] at h
    have h1 := Int.emod_nonneg i (b := (n : Int)) (by lia)
    have h2 := Int.emod_lt_of_pos i (b := (n : Int)) (by lia)
    lia
  | clip =>
    simp only [putPosition, Option.some.injEq] at h
    split at h <;> lia


/-! ### `mapM` in `Option` -/

theorem mapM_eq_some_iff {β γ : Type u} {f : β → Option γ} : {l : List β} → {l' : List γ} →
    (l.mapM f = some l' ↔ ∃ h : l'.length = l.length, ∀ (i : Nat) (hi : i < l.length),
      f l[i] = some (l'[i]'(h ▸ hi)))
  | [], [] => by simp
  | [], _ :: _ => by simp
  | x :: l, l' => by
    rw [List.mapM_cons]
    simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨y, hy, ys, hys, rfl⟩
      obtain ⟨hl, hall⟩ := mapM_eq_some_iff.1 hys
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hy
      | succ i => simpa using hall i (by simpa using hi)
    · rintro ⟨hl, hall⟩
      cases l' with
      | nil => simp at hl
      | cons y ys =>
        refine ⟨y, hall 0 (by simp), ys, ?_, rfl⟩
        exact mapM_eq_some_iff.2 ⟨by simpa using hl, fun i hi => hall (i + 1) (by simpa using hi)⟩

theorem isSome_mapM_iff {β γ : Type u} {f : β → Option γ} : {l : List β} →
    ((l.mapM f).isSome ↔ ∀ x ∈ l, (f x).isSome)
  | [] => by simp
  | x :: l => by
    have ih := isSome_mapM_iff (f := f) (l := l)
    rw [List.mapM_cons]
    simp only [List.forall_mem_cons]
    cases hfx : f x <;> cases hl : l.mapM f <;> simp_all

/-! ### `ix_` -/

theorem length_ixShape {m k n : Nat} (hk : k < m) : (ixShape m k n).length = m := by
  simp [ixShape]; lia

theorem inBounds_replicate_one : {r : Nat} → {i : List Nat} → InBounds i (List.replicate r 1) →
    i = List.replicate r 0
  | 0, [], _ => rfl
  | r + 1, x :: i, h => by
    simp only [List.replicate_succ, inBounds_cons_cons] at h
    simp only [List.replicate_succ, List.cons.injEq]
    exact ⟨by lia, inBounds_replicate_one h.2⟩
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp [List.replicate_succ] at h

/-- A valid multi-index of `ixShape m k n` has zeros on the axes other than `k`. -/
theorem eq_of_inBounds_ixShape {m k n : Nat} {j : List Nat} (hj : InBounds j (ixShape m k n)) :
    j = List.replicate k 0 ++ j.getD k 0 :: List.replicate (m - k - 1) 0 := by
  have hl : (j.take k).length = (List.replicate k 1).length := by
    have := hj.length_eq
    simp [ixShape] at this ⊢
    lia
  rw [← List.take_append_drop k j] at hj
  have h1 := inBounds_replicate_one (hj.append_left hl)
  have h2 := hj.append_right hl
  obtain ⟨x, rest, hxr⟩ : ∃ x rest, j.drop k = x :: rest := by
    cases hd : j.drop k with
    | nil => rw [hd] at h2; simp at h2
    | cons x rest => exact ⟨x, rest, rfl⟩
  rw [hxr] at h2
  have h3 := inBounds_replicate_one h2.2
  have hjk : j.getD k 0 = x := by
    have := congrArg (fun l => l.getD 0 0) hxr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at this
    simpa [List.getD_eq_getElem?_getD] using this
  conv => lhs; rw [← List.take_append_drop k j, h1, hxr, h3]
  rw [hjk]

theorem getD_lt_of_inBounds_ixShape {m k n : Nat} {j : List Nat} (hj : InBounds j (ixShape m k n)) :
    j.getD k 0 < n := by
  have e := eq_of_inBounds_ixShape hj
  rw [e] at hj
  have := hj.append_right (by simp)
  exact this.1

theorem flatIndex_replicate_one_zero : (r : Nat) →
    Shape.flatIndex (List.replicate r 1) (List.replicate r 0) = 0
  | 0 => rfl
  | r + 1 => by
    simp only [List.replicate_succ, Shape.flatIndex_cons_cons, Nat.zero_mul, Nat.zero_add]
    exact flatIndex_replicate_one_zero r

/-- The row-major position of a valid multi-index of `ixShape m k n` is its coordinate `k`. -/
theorem flatIndex_ixShape {m k n : Nat} {j : List Nat} (hj : InBounds j (ixShape m k n)) :
    Shape.flatIndex (ixShape m k n) j = j.getD k 0 := by
  conv => lhs; rw [eq_of_inBounds_ixShape hj]
  rw [ixShape, Shape.flatIndex_append (by simp), flatIndex_replicate_one_zero, Nat.zero_mul,
    Nat.zero_add, Shape.flatIndex_cons_cons, flatIndex_replicate_one_zero]
  simp

/-- The array `x` of shape `[n]` reshaped to `ixShape m k n` has its entry `i` at the multi-index
with `i` on the axis `k` and zeros elsewhere. -/
theorem getElem_reshape_ixShape {β : Type v} [Storage β] (x : NDArray β) {m k n : Nat}
    (hx : x.shape = [n]) (h : (ixShape m k n).size = x.shape.size) (j : List Nat)
    (hj : InBounds j (x.reshape (ixShape m k n) h).shape) :
    (x.reshape (ixShape m k n) h)[j] =
      x[[j.getD k 0]]'(by rw [hx]; exact ⟨getD_lt_of_inBounds_ixShape (by simpa using hj), trivial⟩) := by
  rw [NDArray.getElem_reshape]
  apply NDArray.getElem_congr
  have hj' : InBounds j (ixShape m k n) := by simpa using hj
  have hb : InBounds [j.getD k 0] x.shape := by
    rw [hx]; exact ⟨getD_lt_of_inBounds_ixShape hj', trivial⟩
  rw [flatIndex_ixShape hj']
  conv => lhs; rw [show j.getD k 0 = Shape.flatIndex x.shape [j.getD k 0] by rw [hx]; simp]
  exact Shape.unflattenIndex_flatIndex hb

/-- The positions of the true entries of a Boolean array, in increasing order: NumPy's `nonzero` of
a 1-dimensional Boolean array, as `ix_` computes it. -/
@[expose] def truePositions (x : NDArray Bool) : List Nat :=
  (List.range x.toArray.size).filter fun p => x.toArray.getD p false

theorem pairwise_truePositions (x : NDArray Bool) : (truePositions x).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- The positions of `truePositions` are those of the true entries of a 1-dimensional array. -/
theorem mem_truePositions {x : NDArray Bool} (h1 : x.shape = [x.shape.getD 0 0]) {p : Nat} :
    p ∈ truePositions x ↔ ∃ hp : p < x.shape.getD 0 0, x[[p]]'(by rw [h1]; exact ⟨hp, trivial⟩) = true := by
  have hsz : x.toArray.size = x.shape.getD 0 0 := by
    rw [NDArray.size_toArray, h1]; simp
  simp only [truePositions, List.mem_filter, List.mem_range, hsz]
  constructor
  · rintro ⟨hp, hx⟩
    refine ⟨hp, ?_⟩
    rw [NDArray.getElem_eq_toArray]
    have hf : Shape.flatIndex x.shape [p] = p := by rw [h1]; simp
    simp only [hf]
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by lia), Option.getD_some] at hx
  · rintro ⟨hp, hx⟩
    refine ⟨hp, ?_⟩
    rw [NDArray.getElem_eq_toArray] at hx
    have hf : Shape.flatIndex x.shape [p] = p := by rw [h1]; simp
    simp only [hf] at hx
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by lia), Option.getD_some]
    exact hx

namespace AnyNDArray

/-- `ixOne` fails exactly on an array that is not 1-dimensional. -/
theorem isSome_ixOne_iff {m k : Nat} {a : AnyNDArray} : (ixOne m k a).isSome ↔ a.arr.ndim = 1 := by
  obtain ⟨dt, x⟩ := a
  cases dt <;> simp only [ixOne] <;> split <;> simp_all

/-- The `k`-th of the `m` arrays of `ix_` for a 1-dimensional array `x` of length `n` of a data type
other than `bool`: an array of the same data type and of shape `ixShape m k n` (`n` on the axis `k`,
`1` elsewhere), whose entry with `i` on the axis `k` is `x[[i]]`. -/
theorem ixOne_of_ne_bool {dt : DType} (hdt : dt ≠ .bool) {x : NDArray dt.type} (h1 : x.ndim = 1)
    (m k : Nat) :
    ∃ y : NDArray dt.type, ixOne m k ⟨dt, x⟩ = some ⟨dt, y⟩ ∧
      ∃ hy : y.shape = ixShape m k (x.shape.getD 0 0), ∀ (j : List Nat) (hj : InBounds j y.shape),
        y[j] = x[[j.getD k 0]]'(by
          rw [shape_eq_single h1]
          exact ⟨getD_lt_of_inBounds_ixShape (hy ▸ hj), trivial⟩) := by
  have hs : (ixShape m k (x.shape.getD 0 0)).size = x.shape.size := by
    rw [size_ixShape]; exact congrArg Shape.size (shape_eq_single h1).symm
  refine ⟨x.reshape (ixShape m k (x.shape.getD 0 0)) hs, ?_, by simp, fun j hj => ?_⟩
  · cases dt <;> simp only [ixOne, h1, ↓reduceDIte] <;> exact absurd rfl hdt
  · exact getElem_reshape_ixShape x (shape_eq_single h1) hs j hj

/-- The `k`-th of the `m` arrays of `ix_` for a 1-dimensional Boolean array `x`: as NumPy, the
positions of the true entries of `x` (`truePositions`), as an `int64` array of shape
`ixShape m k p` (`p` the number of true entries on the axis `k`, `1` elsewhere). -/
theorem ixOne_bool {x : NDArray Bool} (h1 : x.ndim = 1) (m k : Nat) :
    ∃ y : NDArray Int64, ixOne m k ⟨.bool, x⟩ = some ⟨.int64, y⟩ ∧
      ∃ hy : y.shape = ixShape m k (truePositions x).length, ∀ (j : List Nat) (hj : InBounds j y.shape),
        y[j] = Int64.ofNat ((truePositions x)[j.getD k 0]'(getD_lt_of_inBounds_ixShape (hy ▸ hj))) := by
  let pos := (truePositions x).map fun p => Int64.ofNat p
  let z : NDArray Int64 := NDArray.ofArray [pos.length] pos.toArray (by simp)
  have hs : (ixShape m k pos.length).size = z.shape.size := by
    rw [size_ixShape]; rfl
  refine ⟨z.reshape (ixShape m k pos.length) hs, ?_, by simp [pos], fun j hj => ?_⟩
  · simp only [ixOne, h1, ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  · rw [getElem_reshape_ixShape z rfl hs j hj, NDArray.getElem_ofArray]
    simp [pos]

/-- `ix_` succeeds exactly when all its arguments are 1-dimensional. -/
theorem isSome_ix?_iff (args : List AnyNDArray) :
    (ix? args).isSome ↔ ∀ a ∈ args, a.arr.ndim = 1 := by
  unfold ix?
  rw [isSome_mapM_iff]
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := h (args[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi]))
    exact isSome_ixOne_iff.1 this
  · rintro h ⟨a, i⟩ hx
    obtain ⟨hi, ha⟩ := List.mem_zipIdx' hx
    show (ixOne args.length i a).isSome
    exact isSome_ixOne_iff.2 (h a (by rw [ha]; exact List.getElem_mem hi))

/-- The results of `ix_`: one array per argument, the `k`-th one being `ixOne` of the `k`-th
argument (`ixOne_of_ne_bool`, `ixOne_bool`). -/
theorem ix?_eq_some_iff {args outs : List AnyNDArray} :
    ix? args = some outs ↔ ∃ h : outs.length = args.length, ∀ (k : Nat) (hk : k < args.length),
      ixOne args.length k args[k] = some (outs[k]'(h ▸ hk)) := by
  unfold ix?
  rw [mapM_eq_some_iff]
  simp

end AnyNDArray

namespace NDArray

/-- The writes happen in order: the last position is written last. -/
theorem size_foldl_writes {α : Type u} (vs : Array α) : ∀ (l : List (Nat × Nat)) (acc : Array α),
    (l.foldl (fun acc (x : Nat × Nat) =>
      if h : 0 < vs.size then acc.set! x.1 (vs[x.2 % vs.size]'(Nat.mod_lt _ h)) else acc) acc).size =
      acc.size
  | [], _ => rfl
  | x :: l, acc => by
    simp only [List.foldl_cons]
    rw [size_foldl_writes vs l]
    split <;> simp

theorem writeCyclic_append {α : Type u} (xs : Array α) (ps : List Nat) (q : Nat) (vs : Array α)
    (hv : 0 < vs.size) :
    writeCyclic xs (ps ++ [q]) vs = (writeCyclic xs ps vs).set! q (vs[ps.length % vs.size]'(
      Nat.mod_lt _ hv)) := by
  unfold writeCyclic
  rw [List.zipIdx_append, List.foldl_append]
  simp [hv]

theorem getElem_foldl_writes_of_not_mem {α : Type u} (vs : Array α) (p : Nat) :
    ∀ (l : List (Nat × Nat)) (acc : Array α), (∀ x ∈ l, x.1 ≠ p) → (h : p < acc.size) →
      (l.foldl (fun acc (x : Nat × Nat) =>
        if h : 0 < vs.size then acc.set! x.1 (vs[x.2 % vs.size]'(Nat.mod_lt _ h)) else acc) acc)[p]'(by
          rw [size_foldl_writes]; exact h) = acc[p]
  | [], _, _, _ => rfl
  | x :: l, acc, hl, h => by
    simp only [List.foldl_cons]
    rw [getElem_foldl_writes_of_not_mem vs p l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (by split <;> simp [h])]
    split
    · simp only [Array.set!_eq_setIfInBounds]
      exact Array.getElem_setIfInBounds_ne _ (hl x List.mem_cons_self)
    · rfl

/-- An entry at a position that is not written is unchanged. -/
theorem getElem_writeCyclic_of_not_mem {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α)
    (p : Nat) (hp : p ∉ ps) (h : p < (writeCyclic xs ps vs).size) :
    (writeCyclic xs ps vs)[p] = xs[p]'(by rwa [size_writeCyclic] at h) := by
  unfold writeCyclic
  apply getElem_foldl_writes_of_not_mem
  intro x hx he
  apply hp
  obtain ⟨hi, hx1⟩ := List.mem_zipIdx' hx
  rw [← he, hx1]
  exact List.getElem_mem hi

/-- The position written last wins: when `r` is the last index of `ps` with the position `ps[r]`,
the entry at `ps[r]` is the value `vs[r mod |vs|]`. -/
theorem getElem_writeCyclic_of_last {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α)
    (hv : 0 < vs.size) (r : Nat) (hr : r < ps.length)
    (hlast : ∀ (r' : Nat) (h' : r' < ps.length), r < r' → ps[r'] ≠ ps[r])
    (h : ps[r] < (writeCyclic xs ps vs).size) :
    (writeCyclic xs ps vs)[ps[r]] = vs[r % vs.size]'(Nat.mod_lt _ hv) := by
  have hsplit : ps = (ps.take r ++ [ps[r]]) ++ ps.drop (r + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hr,
      List.take_append_drop]
  have htr : (ps.take r ++ [ps[r]]).length = r + 1 := by simp; lia
  have hxs : ps[r] < xs.size := by rwa [size_writeCyclic] at h
  have e : writeCyclic xs ps vs = ((ps.drop (r + 1)).zipIdx (r + 1)).foldl
      (fun acc (x : Nat × Nat) =>
        if h : 0 < vs.size then acc.set! x.1 (vs[x.2 % vs.size]'(Nat.mod_lt _ h)) else acc)
      (writeCyclic xs (ps.take r ++ [ps[r]]) vs) := by
    conv => lhs; rw [hsplit]
    unfold writeCyclic
    rw [List.zipIdx_append, List.foldl_append, htr, Nat.zero_add]
  rw [_root_.getElem_congr_coll e]
  refine (getElem_foldl_writes_of_not_mem vs ps[r] _ _ ?_ (by
    rw [size_writeCyclic]; exact hxs)).trans ?_
  · rintro ⟨x, i⟩ hx he
    obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hx
    simp only at he
    rw [h3, List.getElem_drop] at he
    exact hlast _ _ (by lia) he
  · rw [_root_.getElem_congr_coll (writeCyclic_append xs (ps.take r) ps[r] vs hv)]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self]
    congr 2
    simp; lia

variable {α : Type u} [Storage α]

/-- `put?` with positions and values, in a nonempty array, writes the values at the positions. -/
theorem put?_eq (a : NDArray α) (ind : List Int) (v : NDArray α) (mode : PutMode)
    (hi : ind ≠ []) (ha : a.toArray.size ≠ 0) (hv : v.toArray.size ≠ 0) {ps : List Nat}
    (hps : ind.mapM (putPosition mode a.toArray.size) = some ps) :
    a.put? ind v mode = some (ofArray a.shape (writeCyclic a.toArray ps v.toArray)
      (by rw [size_writeCyclic, size_toArray])) := by
  have hi' : ind.isEmpty = false := by cases ind <;> simp_all
  have ha' : a.shape.size ≠ 0 := by simpa using ha
  have hv' : v.shape.size ≠ 0 := by simpa using hv
  have hps' : ind.mapM (putPosition mode a.shape.size) = some ps := by simpa using hps
  simp [put?, hi', ha', hv', hps']

/-- `place?` with a mask of the right size writes the values at the positions where it is true. -/
theorem place?_eq (a : NDArray α) (mask : NDArray Bool) (vals : NDArray α)
    (hm : mask.toArray.size = a.toArray.size)
    (hv : ((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false).isEmpty = true ∨
      vals.toArray.size ≠ 0) :
    a.place? mask vals = some (ofArray a.shape (writeCyclic a.toArray
      ((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false) vals.toArray)
      (by rw [size_writeCyclic, size_toArray])) := by
  unfold place?
  have hc : (!((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false).isEmpty &&
      decide (vals.toArray.size = 0)) = false := by
    rcases hv with hv | hv
    · rw [hv]; rfl
    · simp only [hv, decide_false, Bool.and_false]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte]

/-- The positions of `put` are those of the indices, one per index. -/
theorem putPosition_of_mapM {mode : PutMode} {n : Nat} {ind : List Int} {ps : List Nat}
    (hps : ind.mapM (putPosition mode n) = some ps) :
    ∃ h : ps.length = ind.length, ∀ (r : Nat) (hr : r < ind.length),
      putPosition mode n ind[r] = some (ps[r]'(h ▸ hr)) :=
  mapM_eq_some_iff.1 hps

/-- `putPosition` fails only in the mode `raise`, on a position outside `[-n, n)`. -/
theorem isSome_putPosition_iff {mode : PutMode} {n : Nat} {i : Int} :
    (putPosition mode n i).isSome ↔ (mode = .raise → -(n : Int) ≤ i ∧ i < n) := by
  cases mode with
  | raise => simp only [putPosition]; split <;> simp_all
  | wrap => simp [putPosition]
  | clip => simp only [putPosition]; split <;> simp

/-- `put?` keeps the shape of the array. -/
theorem shape_of_put? {a v b : NDArray α} {ind : List Int} {mode : PutMode}
    (h : a.put? ind v mode = some b) : b.shape = a.shape := by
  unfold put? at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · split at h
        · cases h
        · cases h; rfl

/-- `put?` succeeds exactly when there are no indices, or when the array is nonempty and either
there are no values or every index is valid for the mode (`isSome_putPosition_iff`). -/
theorem isSome_put?_iff {a v : NDArray α} {ind : List Int} {mode : PutMode} :
    (a.put? ind v mode).isSome ↔ ind = [] ∨ (a.shape.size ≠ 0 ∧ (v.shape.size = 0 ∨
      ∀ i ∈ ind, mode = .raise → -(a.shape.size : Int) ≤ i ∧ i < a.shape.size)) := by
  unfold put?
  by_cases hi : ind = []
  · simp [hi]
  · have hi' : ind.isEmpty = false := by cases ind <;> simp_all
    simp only [hi', Bool.false_eq_true, ↓reduceIte, size_toArray, hi, false_or]
    by_cases ha : a.shape.size = 0
    · simp [ha]
    · simp only [ha, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
      by_cases hv : v.shape.size = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte, false_or]
        have := isSome_mapM_iff (f := putPosition mode a.shape.size) (l := ind)
        simp only [isSome_putPosition_iff] at this
        rw [← this]
        split <;> simp_all

theorem ind_ne_nil_of_mapM {mode : PutMode} {n : Nat} {ind : List Int} {ps : List Nat}
    (hps : ind.mapM (putPosition mode n) = some ps) {r : Nat} (hr : r < ps.length) : ind ≠ [] := by
  obtain ⟨hl, -⟩ := putPosition_of_mapM hps
  intro e
  subst e
  simp only [List.length_nil] at hl
  lia

/-- An entry of the result of `put` written by the indices: the value of the last index `r` that
designates its row-major position, `v` taken cyclically (`v.toArray[r mod |v|]`). -/
theorem getElem_put?_of_last {a v b : NDArray α} {ind : List Int} {mode : PutMode} {ps : List Nat}
    (h : a.put? ind v mode = some b) (hps : ind.mapM (putPosition mode a.shape.size) = some ps)
    (hv : v.shape.size ≠ 0) (r : Nat) (hr : r < ps.length)
    (hlast : ∀ (r' : Nat) (h' : r' < ps.length), r < r' → ps[r'] ≠ ps[r])
    (i : List Nat) (hi : InBounds i b.shape) (hpi : Shape.flatIndex a.shape i = ps[r]) :
    b[i] = v.toArray[r % v.toArray.size]'(Nat.mod_lt _ (by
      rw [size_toArray]; exact Nat.pos_of_ne_zero hv)) := by
  have hi' : InBounds i a.shape := by rwa [shape_of_put? h] at hi
  have ha : a.toArray.size ≠ 0 := by
    have := Shape.flatIndex_lt hi'; rw [size_toArray]; lia
  have hps' : ind.mapM (putPosition mode a.toArray.size) = some ps := by rwa [size_toArray]
  rw [put?_eq a ind v mode (ind_ne_nil_of_mapM hps hr) ha (by rwa [size_toArray]) hps',
    Option.some.injEq] at h
  subst h
  rw [getElem_eq_toArray, _root_.getElem_congr_coll (toArray_ofArray _ _ _)]
  simp only [shape_ofArray, hpi]
  exact getElem_writeCyclic_of_last _ _ _ (by rw [size_toArray]; exact Nat.pos_of_ne_zero hv) r hr
    hlast _

/-- An entry of the result of `put` whose row-major position no index designates is unchanged. -/
theorem getElem_put?_of_not_mem {a v b : NDArray α} {ind : List Int} {mode : PutMode}
    {ps : List Nat} (h : a.put? ind v mode = some b)
    (hps : ind.mapM (putPosition mode a.shape.size) = some ps)
    (i : List Nat) (hi : InBounds i b.shape) (hni : Shape.flatIndex a.shape i ∉ ps) :
    b[i] = a[i]'(by rwa [shape_of_put? h] at hi) := by
  have hi' : InBounds i a.shape := by rwa [shape_of_put? h] at hi
  unfold put? at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h; rfl
      · rw [size_toArray] at h
        rw [hps] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [getElem_eq_toArray, getElem_eq_toArray, _root_.getElem_congr_coll (toArray_ofArray _ _ _)]
        simp only [shape_ofArray]
        exact getElem_writeCyclic_of_not_mem _ _ _ _ hni _

/-- In the positions `p < n` where `P` holds, the position `p` comes after the positions below it
where `P` holds. -/
theorem getElem_filter_range_count {P : Nat → Bool} {n p : Nat} (hp : p < n) (hP : P p = true) :
    ∃ h : ((List.range p).filter P).length < ((List.range n).filter P).length,
      ((List.range n).filter P)[((List.range p).filter P).length] = p := by
  have e : (List.range n).filter P = ((List.range p).filter P ++ [p]) ++
      ((List.range (n - (p + 1))).map (p + 1 + ·)).filter P := by
    conv => lhs; rw [show n = (p + 1) + (n - (p + 1)) by lia, List.range_add]
    rw [List.filter_append, List.range_succ, List.filter_append]
    simp [hP]
  have hl : ((List.range p).filter P).length < ((List.range n).filter P).length := by
    rw [e]; simp
  refine ⟨hl, ?_⟩
  simp only [_root_.getElem_congr_coll e]
  rw [List.getElem_append_left (by simp)]
  simp

/-- `place?` keeps the shape of the array. -/
theorem shape_of_place? {a b : NDArray α} {mask : NDArray Bool} {vals : NDArray α}
    (h : a.place? mask vals = some b) : b.shape = a.shape := by
  unfold place? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · cases h; rfl

/-- `place?` succeeds exactly when the mask has as many entries as the array, and there are values
unless the mask has no true entry. -/
theorem isSome_place?_iff {a : NDArray α} {mask : NDArray Bool} {vals : NDArray α} :
    (a.place? mask vals).isSome ↔ mask.shape.size = a.shape.size ∧
      ((∀ (p : Nat) (hp : p < mask.toArray.size), mask.toArray[p] = false) ∨ vals.shape.size ≠ 0) := by
  unfold place?
  have he : ((List.range mask.toArray.size).filter fun p => mask.toArray.getD p false).isEmpty =
      true ↔ ∀ (p : Nat) (hp : p < mask.toArray.size), mask.toArray[p] = false := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    constructor
    · intro h p hp
      have := h p (List.mem_range.2 hp)
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp] using this
    · intro h p hp
      have hp' := List.mem_range.1 hp
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp', h p hp']
  split
  · rename_i hne
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro h; exact absurd (by simpa using h) hne
  · rename_i heq
    simp only [ne_eq, Decidable.not_not] at heq
    have heq' : mask.shape.size = a.shape.size := by simpa using heq
    simp only [heq', true_and]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hc
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
      refine ⟨fun h => ?_, by simpa using hc.2⟩
      have := he.2 h
      rw [hc.1] at this
      cases this
    · rename_i hc
      simp only [Option.isSome_some, true_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
        not_and] at hc
      by_cases hv : vals.shape.size = 0
      · left
        apply he.1
        refine Classical.byContradiction fun hne => ?_
        exact hc (by simpa using hne) (by simpa using hv)
      · right; exact hv

theorem lt_of_getD_eq_true {xs : Array Bool} {p : Nat} (h : xs.getD p false = true) : p < xs.size := by
  rcases Nat.lt_or_ge p xs.size with hp | hp
  · exact hp
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hp] at h

theorem vals_pos_of_place? {a b : NDArray α} {mask : NDArray Bool} {vals : NDArray α}
    (h : a.place? mask vals = some b) {p : Nat} (hm : mask.toArray.getD p false = true) :
    0 < vals.toArray.size := by
  have hp := lt_of_getD_eq_true hm
  unfold place? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
        not_and] at hc
      refine Nat.pos_of_ne_zero fun hv => hc ?_ hv
      rw [← Bool.not_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff]
      intro he
      exact absurd hm (by simpa using he p (List.mem_range.2 hp))

/-- The entries of `place`: where the mask is true, the values in order, cycling through `vals`
(the entry at the row-major position `p` is `vals[c mod |vals|]`, with `c` the number of true
entries of the mask before `p`); elsewhere, the entries of the array. -/
theorem getElem_of_place? {a b : NDArray α} {mask : NDArray Bool} {vals : NDArray α}
    (h : a.place? mask vals = some b) (i : List Nat) (hi : InBounds i b.shape) :
    b[i] = if hm : mask.toArray.getD (Shape.flatIndex a.shape i) false = true then
        vals.toArray[((List.range (Shape.flatIndex a.shape i)).filter
          fun q => mask.toArray.getD q false).length % vals.toArray.size]'(
            Nat.mod_lt _ (vals_pos_of_place? h hm))
      else a[i]'(by rwa [shape_of_place? h] at hi) := by
  have hi' : InBounds i a.shape := by rwa [shape_of_place? h] at hi
  have hb := h
  unfold place? at h
  split at h
  · cases h
  · rename_i heq
    simp only [ne_eq, Decidable.not_not] at heq
    dsimp only at h
    split at h
    · cases h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      rw [getElem_eq_toArray, _root_.getElem_congr_coll (toArray_ofArray _ _ _)]
      simp only [shape_ofArray]
      split
      · rename_i hm
        have hp := lt_of_getD_eq_true hm
        obtain ⟨hl, he⟩ := getElem_filter_range_count (P := fun q => mask.toArray.getD q false) hp hm
        have hnd : ((List.range mask.toArray.size).filter fun q => mask.toArray.getD q false).Nodup :=
          List.nodup_range.filter _
        refine (_root_.getElem_congr_idx he.symm).trans ?_
        exact getElem_writeCyclic_of_last _ _ _ (vals_pos_of_place? hb hm) _ hl (fun r' h' hr' e =>
          absurd ((List.Nodup.getElem_inj hnd).1 e) (by lia)) _
      · rename_i hm
        rw [getElem_eq_toArray]
        apply getElem_writeCyclic_of_not_mem
        intro hmem
        simp only [List.mem_filter] at hmem
        exact hm hmem.2

end NDArray

end Numeric
