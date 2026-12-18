/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.MultiIndex
import all Numeric.NDArray.MultiIndex
public import Numeric.Properties.NDArray.AdvancedIndex
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex
import Numeric.NDArray.Elementwise

/-!
# Properties of `Numeric.NDArray.MultiIndex`

The theorems about the definitions of `Numeric.NDArray.MultiIndex`. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.MultiIndex`, `Numeric.NDArray.MultiIndex.Defs` and
`Numeric.NDArray.MultiIndex.Impl` (the code of the specifications).

* `takeAxes`, the core of indexing with several arrays: `shape_takeAxes`, `getElem_takeAxes`.
* `takeAxes?`: `takeAxes?_isOk_iff` (the arrays broadcast together to a shape `B`, the axes exist,
  and the indices are valid unless `B` has no entries), `takeAxes?_eq_ok`, `shape_of_takeAxes?` (the
  indexed axes replaced by `B`) and `getElem_of_takeAxes?` (the entry at `jp ++ b ++ jq` is the entry
  of `c` at `jp ++ w ++ jq`, with `w` the indices of the arrays at `b`).
* `indexArrays?`: basic indexing without arrays (`indexArrays?_of_not_any`), `indexArraysCore?`
  otherwise (`indexArrays?_of_any`), which is `takeAxes?` on the selection of the basic items, after
  moving the indexed axes to the front when the arrays are not adjacent (`indexArraysCore?_eq_ok`);
  `indexArrays!_eq`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

@[simp] theorem shape_takeAxes (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    (c.takeAxes p xs B hp hB hin).shape = c.shape.take p ++ B ++ c.shape.drop (p + xs.length) := by
  rfl

/-- The entries of `takeAxes`: the entry at `jp ++ b ++ jq` is the entry of `c` at
`jp ++ w ++ jq`, where `w` holds the indices of the arrays `xs` at `b`, counted from the end when
negative. -/
theorem getElem_takeAxes (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia)))
    {jp b jq : List Nat} (hjp : InBounds jp (c.shape.take p)) (hb : InBounds b B)
    (hjq : InBounds jq (c.shape.drop (p + xs.length))) :
    (c.takeAxes p xs B hp hB hin)[jp ++ b ++ jq]'(by
        rw [shape_takeAxes]; exact inBounds_append (inBounds_append hjp hb) hjq) =
      c[jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq]'(by
        have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
          simp [ndim] at hp ⊢; lia
        have := inBounds_append (inBounds_append hjp (inBounds_bcastIndices hB hK hin hb)) hjq
        rwa [shape_split] at this) := by
  simp only [takeAxes, getElem_gather]
  refine getElem_congr ?_ _
  exact takeAxesSource_append (by rw [hjp.length_eq]; simp [ndim] at hp ⊢; lia) hb.length_eq

/-! ### `takeAxes?` -/

theorem broadcastsTo_of_broadcastAll : {ss : List Shape} → {r : Shape} →
    broadcastAll ss = some r → ∀ s ∈ ss, BroadcastsTo s r
  | [], _, _, _, hs => by simp at hs
  | s :: rest, r, h, t, ht => by
    simp only [broadcastAll] at h
    cases hr : broadcastAll rest with
    | none => simp [hr] at h
    | some r' =>
      simp only [hr, Option.bind_some] at h
      have hb := broadcastsTo_of_broadcastShapes h
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hb.1
      · exact (broadcastsTo_of_broadcastAll hr t ht).trans hb.2

/-- `takeAxes?` when the arrays broadcast to a shape `B` with entries: `takeAxes` if the axes exist
and the indices are valid. -/
theorem takeAxes?_eq_ok {c : NDArray α} {p : Nat} {xs : List (NDArray Int)} {B : Shape}
    (hb : broadcastAll (xs.map (·.shape)) = some B) (hB0 : B.size ≠ 0)
    (hp : p + xs.length ≤ c.ndim)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    c.takeAxes? p xs = .ok (c.takeAxes p xs B hp (fun x hx =>
      broadcastsTo_of_broadcastAll hb _ (List.mem_map_of_mem hx)) hin) := by
  have hB : ∀ x ∈ xs, BroadcastsTo x.shape B := fun x hx =>
    broadcastsTo_of_broadcastAll hb _ (List.mem_map_of_mem hx)
  unfold takeAxes?
  simp only [hb, hB0, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hB),
    dite_eq_left_of_eq_true (eq_true hin)]

/-- `takeAxes?` succeeds exactly when the arrays broadcast together, to a shape `B`, the axes they
index exist, and their indices are valid unless `B` has no entries. -/
theorem takeAxes?_isOk_iff {c : NDArray α} {p : Nat} {xs : List (NDArray Int)} :
    (∃ r, c.takeAxes? p xs = .ok r) ↔ ∃ B, broadcastAll (xs.map (·.shape)) = some B ∧
      ∃ hp : p + xs.length ≤ c.ndim, B.size = 0 ∨ ∀ (t : Nat) (ht : t < xs.length),
        IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia)) := by
  constructor
  · rintro ⟨r, h⟩
    unfold takeAxes? at h
    split at h
    · cases h
    · rename_i B hb
      refine ⟨B, hb, ?_⟩
      by_cases hB0 : B.size = 0
      · simp only [hB0, ↓reduceIte, List.length_map] at h
        split at h
        · rename_i hp; exact ⟨hp, Or.inl hB0⟩
        · cases h
      · simp only [hB0, ↓reduceIte] at h
        split at h
        · rename_i hp
          split at h
          · split at h
            · rename_i hin; exact ⟨hp, Or.inr hin⟩
            · cases h
          · cases h
        · cases h
  · rintro ⟨B, hb, hp, hor⟩
    by_cases hB0 : B.size = 0
    · unfold takeAxes?
      simp only [hb, hB0, ↓reduceIte]
      have hp' : p + (xs.map fun _ => (NDArray.full B 0 : NDArray Int)).length ≤ c.ndim := by
        simpa using hp
      have hB : ∀ x ∈ xs.map (fun _ => (NDArray.full B 0 : NDArray Int)), BroadcastsTo x.shape B := by
        intro x hx
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
        exact broadcastsTo_refl B
      have hin : ∀ (t : Nat) (ht : t < (xs.map fun _ => (NDArray.full B 0 : NDArray Int)).length),
          IndicesIn (xs.map fun _ => (NDArray.full B 0 : NDArray Int))[t]
            (((c.shape.drop p).take (xs.map fun _ => (NDArray.full B 0 : NDArray Int)).length)[t]'(by
              simp only [List.length_take, List.length_drop, List.length_map] at ht ⊢
              simp only [ndim, List.length_map] at hp'
              lia)) := by
        intro t ht x hx
        exfalso
        have hl : ((xs.map fun _ => (NDArray.full B 0 : NDArray Int))[t]).toList.length = 0 := by
          simp [hB0]
        rw [List.length_eq_zero_iff.1 hl] at hx
        simp at hx
      rw [dite_eq_left_of_eq_true (eq_true hp'), dite_eq_left_of_eq_true (eq_true hB),
        dite_eq_left_of_eq_true (eq_true hin)]
      exact ⟨_, rfl⟩
    · rcases hor with hor | hin
      · exact absurd hor hB0
      · exact ⟨_, takeAxes?_eq_ok hb hB0 hp hin⟩

/-- The shape of `takeAxes?`: the axes `p, …` of `c` indexed by the arrays are replaced by their
broadcast shape `B`. -/
theorem shape_of_takeAxes? {c r : NDArray α} {p : Nat} {xs : List (NDArray Int)} {B : Shape}
    (hb : broadcastAll (xs.map (·.shape)) = some B) (h : c.takeAxes? p xs = .ok r) :
    r.shape = c.shape.take p ++ B ++ c.shape.drop (p + xs.length) := by
  unfold takeAxes? at h
  rw [hb] at h
  by_cases hB0 : B.size = 0
  · simp only [hB0, ↓reduceIte] at h
    split at h
    · split at h
      · split at h
        · cases h; simp
        · cases h
      · cases h
    · cases h
  · simp only [hB0, ↓reduceIte] at h
    split at h
    · split at h
      · split at h
        · cases h; simp
        · cases h
      · cases h
    · cases h

theorem takeAxes?_ok_of_size_ne_zero {c r : NDArray α} {p : Nat} {xs : List (NDArray Int)} {B : Shape}
    (hb : broadcastAll (xs.map (·.shape)) = some B) (h : c.takeAxes? p xs = .ok r) (hB0 : B.size ≠ 0) :
    ∃ (hp : p + xs.length ≤ c.ndim) (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))),
      r = c.takeAxes p xs B hp (fun x hx =>
        broadcastsTo_of_broadcastAll hb _ (List.mem_map_of_mem hx)) hin := by
  obtain ⟨B', hb', hp, hor⟩ := takeAxes?_isOk_iff.1 ⟨r, h⟩
  rw [hb] at hb'
  cases hb'
  rcases hor with hor | hin
  · exact absurd hor hB0
  · refine ⟨hp, hin, ?_⟩
    rw [takeAxes?_eq_ok hb hB0 hp hin] at h
    cases h
    rfl

theorem inBounds_of_takeAxes? {c r : NDArray α} {p : Nat} {xs : List (NDArray Int)} {B : Shape}
    (hb : broadcastAll (xs.map (·.shape)) = some B) (h : c.takeAxes? p xs = .ok r)
    {jp b jq : List Nat} (hjp : InBounds jp (c.shape.take p)) (hbB : InBounds b B)
    (hjq : InBounds jq (c.shape.drop (p + xs.length))) :
    InBounds (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq) c.shape := by
  have hB0 : B.size ≠ 0 := by have := flatIndex_lt hbB; lia
  obtain ⟨hp, hin, -⟩ := takeAxes?_ok_of_size_ne_zero hb h hB0
  have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
    simp [ndim] at hp ⊢; lia
  have := inBounds_append (inBounds_append hjp (inBounds_bcastIndices (fun x hx =>
    broadcastsTo_of_broadcastAll hb _ (List.mem_map_of_mem hx)) hK hin hbB)) hjq
  rwa [shape_split] at this

/-- The entries of `takeAxes?`: the entry at `jp ++ b ++ jq` is the entry of `c` at `jp ++ w ++ jq`,
where `w` holds the indices of the arrays at `b` (broadcast), counted from the end when negative. -/
theorem getElem_of_takeAxes? {c r : NDArray α} {p : Nat} {xs : List (NDArray Int)} {B : Shape}
    (hb : broadcastAll (xs.map (·.shape)) = some B) (h : c.takeAxes? p xs = .ok r)
    {jp b jq : List Nat} (hjp : InBounds jp (c.shape.take p)) (hbB : InBounds b B)
    (hjq : InBounds jq (c.shape.drop (p + xs.length))) :
    r[jp ++ b ++ jq]'(by
        rw [shape_of_takeAxes? hb h]; exact inBounds_append (inBounds_append hjp hbB) hjq) =
      c[jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq]'(
        inBounds_of_takeAxes? hb h hjp hbB hjq) := by
  have hB0 : B.size ≠ 0 := by have := flatIndex_lt hbB; lia
  obtain ⟨hp, hin, rfl⟩ := takeAxes?_ok_of_size_ne_zero hb h hB0
  exact getElem_takeAxes c p xs B hp _ hin hjp hbB hjq

/-! ### `indexArrays?` -/

/-- Without arrays among the items, `indexArrays?` is basic indexing. -/
theorem indexArrays?_of_not_any {a : NDArray α} {items : List AdvItem}
    (h : items.any (·.isArray) = false) :
    a.indexArrays? items = a.index? (items.filterMap fun | .basic it => some it | _ => none) := by
  unfold indexArrays?
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- With an array among the items, `indexArrays?` is `indexArraysCore?`. -/
theorem indexArrays?_of_any {a : NDArray α} {items : List AdvItem}
    (h : items.any (·.isArray) = true) : a.indexArrays? items = a.indexArraysCore? items := by
  simp [indexArrays?, h]

/-- `indexArraysCore?`, when it succeeds: the items are prepared (`prepareItems`), their basic part
resolves into `ops`, and the result is `takeAxes?` of the arrays `arrAxes` on the selection `c` of
`ops` (`index`, or `a` itself when `ops` selects every entry in place): along the axes of the arrays
when they are adjacent, after moving these axes to the front otherwise. The entries of `c` are given by
`getElem_index`, and those of the result by `getElem_of_takeAxes?`. -/
theorem indexArraysCore?_eq_ok {a r : NDArray α} {items : List AdvItem}
    (h : a.indexArraysCore? items = .ok r) :
    ∃ ps ops, prepareItems items a.ndim = .ok ps ∧
      ∃ hops : resolveIndex (basicItems ps) a.shape = .ok ops,
      let c := if AxisSel.isIdentity ops a.shape then a else a.index ops (resolveIndex_valid hops)
      let ks := (arrAxes ps 0).map (·.2)
      let xs := (arrAxes ps 0).map (·.1)
      (arrsAdjacent ps = true → c.takeAxes? (ks.headD 0) xs = .ok r) ∧
      (arrsAdjacent ps = false → ∃ hperm : IsPermutation (ks ++ (List.range c.ndim).filter (· ∉ ks)) c.ndim,
        (c.permuteDims _ hperm).takeAxes? 0 xs = .ok r) := by
  unfold indexArraysCore? at h
  split at h
  · cases h
  · rename_i ps hps
    split at h
    · cases h
    · rename_i ops hops
      refine ⟨ps, ops, hps, hops, ?_⟩
      have hc0 : (if AxisSel.isIdentity ops a.shape = true then a
          else a.index ops (resolveIndex_valid hops)) = a.index ops (resolveIndex_valid hops) := by
        split
        · rename_i hi; exact (index_of_isIdentity a _ hi).symm
        · rfl
      generalize hc : (if AxisSel.isIdentity ops a.shape = true then a
        else a.index ops (resolveIndex_valid hops)) = c
      rw [hc0] at hc
      rw [hc] at h
      by_cases h1 : ((maskAxes ps 0).all fun (k, n) => c.shape.getD k 0 == n || n == 0) = true
      · by_cases h2 : ((intAxes ps 0).all fun (i, k) => (normalizeIndex (c.shape.getD k 0) i).isSome) = true
        · simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hadj : arrsAdjacent ps = true
          · simp only [hadj, ↓reduceIte] at h
            exact ⟨fun _ => h, fun h' => by rw [hadj] at h'; cases h'⟩
          · simp only [hadj, Bool.false_eq_true, ↓reduceIte] at h
            refine ⟨fun h' => absurd h' hadj, fun _ => ?_⟩
            split at h
            · rename_i hperm
              exact ⟨hperm, h⟩
            · cases h
        · simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h
          cases h
      · simp only [h1, Bool.not_false, ↓reduceIte] at h
        cases h

/-- `indexArrays!` is `indexArrays?` when it succeeds. -/
theorem indexArrays!_eq {a b : NDArray α} {items : List AdvItem} (h : a.indexArrays? items = .ok b) :
    a.indexArrays! items = b := by
  unfold indexArrays!; rw [h]

end NDArray

end Numeric
