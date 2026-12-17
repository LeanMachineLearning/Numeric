/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Histogram
public import Numeric.Spec.NDArray.Search
public import Numeric.Spec.NDArray.Creation
import all Numeric.NDArray.Histogram
import all Numeric.NDArray.Basic

/-!
# Properties of `Numeric.NDArray.Histogram`

* `bincount`: `binValues?_eq_some_iff` and `isSome_bincount?_iff` (when it succeeds),
  `shape_bincount?` (`bincountLength`: `lt_bincountLength`, `le_bincountLength`,
  `bincountLength_le`) and `getElem_bincount?` (entry `v` is the number of occurrences of `v`,
  `getElem_counts`). With weights: `isSome_bincountWeights?_iff`, `shape_bincountWeights?`,
  `getElem_bincountWeights?` (entry `v` is the sum, from `0` and in order, of the weights of the
  occurrences of `v`, `getElem_weightedCounts`).
* `digitize`: `isSome_digitize?_iff`, `shape_digitize?`, and, for bins sorted for a lawful sort
  order, `digitize?_spec_increasing` and `digitize?_spec_decreasing`: each entry is the index `i` of
  the bin of `x`, with `bins[i-1] ≤ x < bins[i]` (`bins[i-1] < x ≤ bins[i]` if `right`), or
  `bins[i-1] > x ≥ bins[i]` for decreasing bins, as in NumPy. `digitize?_increasing` and
  `digitize?_decreasing` reduce `digitize?` to `searchsorted`.
* `histogram`: `isSome_histogram?_iff` and `isSome_histogramInt?_iff` (when they succeed, from the
  outer edges: `histOuterFloat_some`, `histOuterFloat_none_of_size_eq_zero`,
  `histOuterFloat_none_of_size_ne_zero`, `histOuterInt_some`, `histOuterInt_nil`,
  `histOuterInt_none_of_ne_nil`, and the increasing edges: `histEdges_eq_some_iff`); the edges are
  those of `histEdges` (`histEdges_of_histogramOf`, `getElem_histEdges`: NumPy's `linspace`); count
  `i` is the number of entries in the range whose bin (`histBin`) is `i`
  (`getElem_histogramOf_fst`), and the counts sum to the number of entries in the range with a bin
  (`sum_histogramOf_fst`); with weights, the counts are sums of the weights by blocks of `65536`
  entries in a fixed order (`getElem_histogramWeightedOf_fst`, `getElem_histWeighted`).
* `histBin_eq_of_near`: the corrections of `histBin` by comparison with the edges find the bin `j`
  of `x` (`edges[j] ≤ x < edges[j+1]`, the last bin closed) when the estimate computed in floating
  point is within one of `j`. By comparisons alone, without this hypothesis on the floating-point
  estimate, `histBin` need not find the bin of `x`.
-/

public section

namespace Numeric

open Shape

/-- Adding one at each value of `xs` adds to the entry `v` the number of occurrences of `v`. -/
theorem getElem_foldl_counts (xs : List Nat) (v : Nat) :
    ∀ (init : Array Nat) (hv : v < init.size),
      (xs.foldl (fun acc u => acc.modify u (· + 1)) init)[v]'(by
        rwa [size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..)]) = init[v] + xs.count v := by
  induction xs with
  | nil => intro init hv; simp
  | cons u xs ih =>
    intro init hv
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using hv), Array.getElem_modify, List.count_cons]
    split <;> simp_all <;> lia

/-- Entry `v` of `counts` is the number of occurrences of `v`. -/
theorem getElem_counts (xs : List Nat) (len v : Nat) (hv : v < (counts xs len).size) :
    (counts xs len)[v] = xs.count v := by
  have hv' : v < (Array.replicate len 0).size := by
    rwa [counts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..)] at hv
  simp only [counts]
  rw [getElem_foldl_counts xs v _ hv']
  simp

/-- Adding the weights at each value adds to the entry `v`, in order, the weights of `v`. -/
theorem getElem_foldl_weighted (xs : List (Nat × Float)) (v : Nat) :
    ∀ (init : Array Float) (hv : v < init.size),
      (xs.foldl (fun acc p => acc.modify p.1 (· + p.2)) init)[v]'(by
        rwa [size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..)]) =
        ((xs.filter (·.1 == v)).map (·.2)).foldl (· + ·) init[v] := by
  induction xs with
  | nil => intro init hv; simp
  | cons u xs ih =>
    intro init hv
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using hv), Array.getElem_modify, List.filter_cons]
    by_cases h : u.1 = v
    · simp [h]
    · simp [h]

/-- Entry `v` of `weightedCounts` is the sum, from `0` and in the order of `xs`, of the weights of
the occurrences of `v`. -/
theorem getElem_weightedCounts (xs : List (Nat × Float)) (len v : Nat)
    (hv : v < (weightedCounts xs len).size) :
    (weightedCounts xs len)[v] = ((xs.filter (·.1 == v)).map (·.2)).foldl (· + ·) 0 := by
  have hv' : v < (Array.replicate len (0 : Float)).size := by
    rwa [weightedCounts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..)] at hv
  simp only [weightedCounts]
  rw [getElem_foldl_weighted xs v _ hv']
  simp

/-- Adding one at each value of `L` below the size of `init` adds to the sum the number of these
values. -/
theorem sum_foldl_counts (L : List Nat) : ∀ (init : Array Nat),
    (L.foldl (fun acc v => acc.modify v (· + 1)) init).toList.sum =
      init.toList.sum + L.countP (· < init.size) := by
  induction L with
  | nil => intro init; simp
  | cons v L ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih, Array.size_modify, List.countP_cons]
    have : (init.modify v (· + 1)).toList.sum =
        init.toList.sum + if v < init.size then 1 else 0 := by
      rw [Array.toList_modify]
      by_cases hv : v < init.size
      · obtain ⟨l₁, a, l₂, he, -, hm⟩ :=
          List.exists_of_modify (· + 1) (l := init.toList) (i := v) (by simpa using hv)
        rw [hm, he]
        simp [hv]
        lia
      · rw [List.modify_eq_self (by simp; lia)]
        simp [hv]
    rw [this]
    split <;> simp_all <;> lia

/-- The counts of `counts xs len` sum to the number of entries of `xs` below `len`. -/
theorem sum_counts (xs : List Nat) (len : Nat) : (counts xs len).toList.sum = xs.countP (· < len) := by
  rw [counts, sum_foldl_counts]
  simp

/-- A value of `xs`, or a value below `init`, is below the fold of `max m (v + 1)`. -/
theorem lt_foldl_max_succ {v : Nat} : ∀ (xs : List Nat) (init : Nat), v ∈ xs ∨ v < init →
    v < xs.foldl (fun m v => max m (v + 1)) init
  | [], init, h => by simpa using h
  | u :: xs, init, h => by
    simp only [List.foldl_cons]
    apply lt_foldl_max_succ
    simp only [List.mem_cons] at h
    rcases h with (rfl | h) | h
    · right; lia
    · left; exact h
    · right; lia

/-- `bincountLength` is above every value. -/
theorem lt_bincountLength {xs : List Nat} {v : Nat} (hv : v ∈ xs) (minlength : Nat) :
    v < bincountLength xs minlength := by
  have := lt_foldl_max_succ xs 0 (Or.inl hv)
  simp only [bincountLength]
  lia

/-- `bincountLength` is at least `minlength`. -/
theorem le_bincountLength (xs : List Nat) (minlength : Nat) : minlength ≤ bincountLength xs minlength := by
  simp only [bincountLength]
  lia

/-- `bincountLength` is the least length above every value and at least `minlength`. -/
theorem bincountLength_le {xs : List Nat} {minlength L : Nat} (hv : ∀ v ∈ xs, v < L)
    (hm : minlength ≤ L) : bincountLength xs minlength ≤ L := by
  have : ∀ init, init ≤ L → xs.foldl (fun m v => max m (v + 1)) init ≤ L := by
    induction xs with
    | nil => intro init h; simpa using h
    | cons u xs ih =>
      intro init h
      simp only [List.foldl_cons]
      have := hv u List.mem_cons_self
      exact ih (fun v hv' => hv v (List.mem_cons_of_mem _ hv')) _ (by lia)
  have := this 0 (Nat.zero_le _)
  simp only [bincountLength]
  lia

namespace NDArray

variable {α : Type} [Storage α]

/-- `bincount?` is `counts` of the values of `binValues?`, of length `bincountLength`. -/
theorem bincount?_eq [AsType α Int64] (x : NDArray α) (minlength : Nat) :
    x.bincount? minlength = x.binValues?.map fun vs =>
      ofArray [bincountLength vs minlength] (counts vs (bincountLength vs minlength)) (by
        rw [counts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..), Array.size_replicate]
        simp) := by
  unfold bincount?
  cases x.binValues? <;> rfl

/-- The entries of the array of `bincount?_eq`: entry `v` is the number of occurrences of `v`. -/
theorem getElem_ofArray_counts (vs : List Nat) (len v : Nat) (h : (counts vs len).size = Shape.size [len])
    (hr : InBounds [v] (ofArray [len] (counts vs len) h).shape) :
    (ofArray [len] (counts vs len) h)[[v]] = vs.count v := by
  rw [getElem_ofArray]
  rw [_root_.getElem_congr_idx (show flatIndex [len] [v] = v by simp [flatIndex])]
  exact getElem_counts ..

/-- `digitize` with non-decreasing bins: `searchsorted` on the other side. -/
theorem digitize?_increasing [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool)
    (h1 : bins.ndim = 1) (hm : monotonicity (bins.toList.map AsType.cast) = 1) :
    x.digitize? bins right = some (searchsorted bins x !right) := by
  simp [digitize?, h1, hm]

/-- `digitize` with non-increasing bins: the number of bins minus `searchsorted` in the reversed
bins. -/
theorem digitize?_decreasing [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool)
    (h1 : bins.ndim = 1) (hm : monotonicity (bins.toList.map AsType.cast) = -1) :
    x.digitize? bins right = some ((searchsorted (ofArray [bins.toArray.size] bins.toArray.reverse
      (by simp)) x !right).map (bins.toArray.size - ·)) := by
  simp [digitize?, h1, hm]

/-- `digitize?` fails on bins that are not monotonic. -/
theorem digitize?_eq_none [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool)
    (hm : monotonicity (bins.toList.map AsType.cast) = 0) : x.digitize? bins right = none := by
  simp [digitize?, hm]

/-- `monotonicity` is `1`, `-1` or `0`. -/
theorem monotonicity_cases (l : List Float) :
    monotonicity l = 1 ∨ monotonicity l = -1 ∨ monotonicity l = 0 := by
  unfold monotonicity
  repeat' split
  all_goals simp

/-- `digitize?` succeeds exactly when the bins are 1-dimensional and monotonic, as `float64`. -/
theorem isSome_digitize?_iff [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool) :
    (x.digitize? bins right).isSome ↔
      bins.ndim = 1 ∧ monotonicity (bins.toList.map AsType.cast) ≠ 0 := by
  by_cases h1 : bins.ndim = 1
  · rcases monotonicity_cases (bins.toList.map AsType.cast) with hm | hm | hm
    · simp [digitize?_increasing x bins right h1 hm, h1, hm]
    · simp [digitize?_decreasing x bins right h1 hm, h1, hm]
    · simp [digitize?_eq_none x bins right hm, hm]
  · simp [digitize?, h1]

/-- `digitize?` has the shape of `x`. -/
theorem shape_digitize? [SortOrder α] [AsType α Float] {x bins : NDArray α} {right : Bool}
    {r : NDArray Nat} (h : x.digitize? bins right = some r) : r.shape = x.shape := by
  have h1 : bins.ndim = 1 := by
    by_cases h1 : bins.ndim = 1
    · exact h1
    · simp [digitize?, h1] at h
  rcases monotonicity_cases (bins.toList.map AsType.cast) with hm | hm | hm
  · rw [digitize?_increasing x bins right h1 hm] at h; cases h; simp
  · rw [digitize?_decreasing x bins right h1 hm] at h; cases h; simp
  · rw [digitize?_eq_none x bins right hm] at h; cases h

/-- `digitize?` with non-decreasing bins (`monotonicity` `1`), sorted for a lawful sort order: the
entry `i` of the result at `j` is the index of the bin of `x[j]`: the bins before position `i` are at
most `x[j]` and the others are above it (`bins[i-1] ≤ x[j] < bins[i]`); if `right`, the bins before
position `i` are below `x[j]` and the others at least `x[j]` (`bins[i-1] < x[j] ≤ bins[i]`), as in
NumPy. -/
theorem digitize?_spec_increasing [SortOrder α] [LawfulSortOrder α] [AsType α Float]
    {x bins : NDArray α} {right : Bool} {r : NDArray Nat} (h : x.digitize? bins right = some r)
    (hm : monotonicity (bins.toList.map AsType.cast) = 1)
    (hs : bins.toList.Pairwise fun a b => SortOrder.le a b) (j : List Nat)
    (hj : InBounds j r.shape) :
    r[j] ≤ bins.toArray.size ∧
      (∀ k (hk : k < bins.toArray.size), k < r[j] →
        (if right then !SortOrder.le (x[j]'(shape_digitize? h ▸ hj)) bins.toArray[k]
          else SortOrder.le bins.toArray[k] (x[j]'(shape_digitize? h ▸ hj))) = true) ∧
      (∀ k (hk : k < bins.toArray.size), r[j] ≤ k →
        (if right then !SortOrder.le (x[j]'(shape_digitize? h ▸ hj)) bins.toArray[k]
          else SortOrder.le bins.toArray[k] (x[j]'(shape_digitize? h ▸ hj))) = false) := by
  have h1 : bins.ndim = 1 := by
    by_cases h1 : bins.ndim = 1
    · exact h1
    · simp [digitize?, h1] at h
  have e := h
  rw [digitize?_increasing x bins right h1 hm] at e
  cases e
  have := searchsorted_spec x (!right) hs j hj
  cases right <;> exact this

/-- `digitize?` with non-increasing bins (`monotonicity` `-1`), sorted downwards for a lawful sort
order: the entry `i` of the result at `j` is the index of the bin of `x[j]`: the bins before position
`i` are above `x[j]` and the others at most `x[j]` (`bins[i-1] > x[j] ≥ bins[i]`); if `right`, the
bins before position `i` are at least `x[j]` and the others below it
(`bins[i-1] ≥ x[j] > bins[i]`), as in NumPy. -/
theorem digitize?_spec_decreasing [SortOrder α] [LawfulSortOrder α] [AsType α Float]
    {x bins : NDArray α} {right : Bool} {r : NDArray Nat} (h : x.digitize? bins right = some r)
    (hm : monotonicity (bins.toList.map AsType.cast) = -1)
    (hs : bins.toList.Pairwise fun a b => SortOrder.le b a) (j : List Nat)
    (hj : InBounds j r.shape) :
    r[j] ≤ bins.toArray.size ∧
      (∀ k (hk : k < bins.toArray.size), k < r[j] →
        (if right then !SortOrder.le (x[j]'(shape_digitize? h ▸ hj)) bins.toArray[k]
          else SortOrder.le bins.toArray[k] (x[j]'(shape_digitize? h ▸ hj))) = false) ∧
      (∀ k (hk : k < bins.toArray.size), r[j] ≤ k →
        (if right then !SortOrder.le (x[j]'(shape_digitize? h ▸ hj)) bins.toArray[k]
          else SortOrder.le bins.toArray[k] (x[j]'(shape_digitize? h ▸ hj))) = true) := by
  have h1 : bins.ndim = 1 := by
    by_cases h1 : bins.ndim = 1
    · exact h1
    · simp [digitize?, h1] at h
  have hx : InBounds j x.shape := shape_digitize? h ▸ hj
  have e := h
  rw [digitize?_decreasing x bins right h1 hm] at e
  cases e
  have hrt : (ofArray [bins.toArray.size] bins.toArray.reverse (by simp)).toArray =
      bins.toArray.reverse := by simp
  have hs' : (ofArray [bins.toArray.size] bins.toArray.reverse (by simp)).toList.Pairwise
      fun a b => SortOrder.le a b := by
    simp only [toList, hrt, Array.toList_reverse, List.pairwise_reverse]
    exact hs
  have hjs : InBounds j (searchsorted (ofArray [bins.toArray.size] bins.toArray.reverse
      (by simp)) x !right).shape := by simpa using hx
  obtain ⟨h2, h3, h4⟩ := searchsorted_spec x (!right) hs' j hjs
  have hsz : (ofArray [bins.toArray.size] bins.toArray.reverse (by simp)).toArray.size =
      bins.toArray.size := by simp
  rw [getElem_map]
  generalize (searchsorted (ofArray [bins.toArray.size] bins.toArray.reverse (by simp)) x
    !right)[j] = s at h2 h3 h4 ⊢
  refine ⟨by lia, fun k hk hks => ?_, fun k hk hks => ?_⟩
  · have := h4 (bins.toArray.size - 1 - k) (by lia) (by lia)
    simp only [hrt, Array.getElem_reverse] at this
    simp only [show bins.toArray.size - 1 - (bins.toArray.size - 1 - k) = k by lia] at this
    cases right <;> exact this
  · have := h3 (bins.toArray.size - 1 - k) (by lia) (by lia)
    simp only [hrt, Array.getElem_reverse] at this
    simp only [show bins.toArray.size - 1 - (bins.toArray.size - 1 - k) = k by lia] at this
    cases right <;> exact this


/-- `counts xs len` has `len` entries. -/
theorem size_counts (xs : List Nat) (len : Nat) : (counts xs len).size = len := by
  rw [counts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..), Array.size_replicate]

/-- `histEdges` gives `n + 1` edges. -/
theorem size_histEdges {first last : Float} {n : Nat} {edges : Array Float}
    (h : histEdges first last n = some edges) : edges.size = n + 1 := by
  unfold histEdges at h
  dsimp only at h
  split at h
  · cases h
  · cases h; simp [NDArray.shape_linspace]

/-- `histogram` with `n` bins: `n` counts and `n + 1` edges. -/
theorem shape_histogramOf {xs : List Float} {outer : Float × Float × Float} {n : Nat}
    {r : NDArray Nat × NDArray Float} (h : histogramOf xs outer n = some r) :
    r.1.shape = [n] ∧ r.2.shape = [n + 1] := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramOf at h
  simp only [Option.bind_eq_bind] at h
  cases he : histEdges first last n with
  | none => simp [he] at h
  | some edges =>
    simp only [he, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [histCounts, size_counts, size_histEdges he]

/-! ### `bincount` -/

/-- `binValues?` succeeds on a 1-dimensional array without negative entries (as `int64`), with these
entries as natural numbers. -/
theorem binValues?_eq_some_iff [AsType α Int64] (x : NDArray α) (vs : List Nat) :
    x.binValues? = some vs ↔ x.ndim = 1 ∧ (∀ v ∈ x.toList, 0 ≤ (AsType.cast v : Int64).toInt) ∧
      vs = x.toList.map fun v => (AsType.cast v : Int64).toInt.toNat := by
  unfold binValues?
  by_cases h1 : x.ndim = 1
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    split
    · rename_i h
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, decide_eq_true_eq] at h
      simp only [Option.some.injEq, List.map_map]
      constructor
      · rintro rfl; exact ⟨h, rfl⟩
      · rintro ⟨-, rfl⟩; rfl
    · rename_i h
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, decide_eq_true_eq] at h
      simp only [reduceCtorEq, false_iff, not_and]
      exact fun h' => absurd h' h
  · simp [h1]

/-- `bincount?` succeeds exactly when `binValues?` does: on 1-dimensional arrays without negative
entries. -/
theorem isSome_bincount?_iff [AsType α Int64] (x : NDArray α) (minlength : Nat) :
    (x.bincount? minlength).isSome ↔ x.binValues?.isSome := by
  rw [bincount?_eq]
  cases x.binValues? <;> simp

/-- The shape of `bincount?`: `bincountLength`, one more than the largest value, at least
`minlength`. -/
theorem shape_bincount? [AsType α Int64] {x : NDArray α} {minlength : Nat} {r : NDArray Nat}
    (h : x.bincount? minlength = some r) {vs : List Nat} (hx : x.binValues? = some vs) :
    r.shape = [bincountLength vs minlength] := by
  rw [bincount?_eq, hx] at h
  cases h
  rfl

/-- Entry `v` of `bincount?` is the number of entries of `x` equal to `v`. -/
theorem getElem_bincount? [AsType α Int64] {x : NDArray α} {minlength : Nat} {r : NDArray Nat}
    (h : x.bincount? minlength = some r) {vs : List Nat} (hx : x.binValues? = some vs) (v : Nat)
    (hv : InBounds [v] r.shape) : r[[v]] = vs.count v := by
  rw [bincount?_eq, hx] at h
  cases h
  exact getElem_ofArray_counts ..

/-- `bincountWeights?` is `weightedCounts` of the values of `binValues?` and of the weights, as
`float64`, when the weights are 1-dimensional with one weight per value. -/
theorem bincountWeights?_eq {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    (x : NDArray α) (w : NDArray β) (minlength : Nat) :
    x.bincountWeights? w minlength = x.binValues?.bind fun vs =>
      if w.ndim ≠ 1 ∨ w.toList.length ≠ vs.length then none
      else some (ofArray [bincountLength vs minlength]
        (weightedCounts (vs.zip (w.toList.map AsType.cast)) (bincountLength vs minlength)) (by
          rw [weightedCounts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..),
            Array.size_replicate]; simp)) := by
  unfold bincountWeights?
  cases x.binValues? <;> rfl

/-- `bincountWeights?` succeeds exactly when `binValues?` does and the weights are 1-dimensional with
one weight per entry. -/
theorem isSome_bincountWeights?_iff {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    (x : NDArray α) (w : NDArray β) (minlength : Nat) :
    (x.bincountWeights? w minlength).isSome ↔
      ∃ vs, x.binValues? = some vs ∧ w.ndim = 1 ∧ w.toList.length = vs.length := by
  rw [bincountWeights?_eq]
  cases x.binValues? with
  | none => simp
  | some vs =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    split
    · rename_i hc
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro h1 h2
      rcases hc with hc | hc
      · exact hc h1
      · exact hc h2
    · rename_i hc
      simp only [not_or, Decidable.not_not] at hc
      simp [hc]

/-- The shape of `bincountWeights?`: `bincountLength`, as `bincount?`. -/
theorem shape_bincountWeights? {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    {x : NDArray α} {w : NDArray β} {minlength : Nat} {r : NDArray Float}
    (h : x.bincountWeights? w minlength = some r) {vs : List Nat} (hx : x.binValues? = some vs) :
    r.shape = [bincountLength vs minlength] := by
  rw [bincountWeights?_eq, hx, Option.bind_some] at h
  split at h
  · cases h
  · cases h; rfl

/-- Entry `v` of `bincountWeights?` is the sum, from `0` and in the order of `x`, of the weights
(converted to `float64`) of the entries of `x` equal to `v`. -/
theorem getElem_bincountWeights? {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    {x : NDArray α} {w : NDArray β} {minlength : Nat} {r : NDArray Float}
    (h : x.bincountWeights? w minlength = some r) {vs : List Nat} (hx : x.binValues? = some vs)
    (v : Nat) (hv : InBounds [v] r.shape) :
    r[[v]] = (((vs.zip (w.toList.map AsType.cast)).filter (·.1 == v)).map (·.2)).foldl (· + ·) 0 := by
  rw [bincountWeights?_eq, hx, Option.bind_some] at h
  split at h
  · cases h
  · cases h
    rw [getElem_ofArray]
    rw [_root_.getElem_congr_idx (show flatIndex [bincountLength vs minlength] [v] = v by
      simp [flatIndex])]
    exact getElem_weightedCounts ..

/-! ### `histogram` -/

/-- `histEdges` succeeds with the `n + 1` values of `linspace first last (n + 1)` when they are
increasing (no edge is at least the next one). -/
theorem histEdges_eq_some_iff (first last : Float) (n : Nat) (edges : Array Float) :
    histEdges first last n = some edges ↔ edges = (linspace first last (n + 1)).toArray ∧
      ∀ i < n, ¬ (edges.getD i 0 ≥ edges.getD (i + 1) 0) := by
  unfold histEdges
  dsimp only
  split
  · rename_i h
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨i, hi, h⟩ := h
    simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl h'
    exact h' i hi h
  · rename_i h
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, not_exists, not_and] at h
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨rfl, h⟩
    · rintro ⟨rfl, -⟩; rfl

/-- The edges of `histEdges`: edge `i` is NumPy's `linspace` value `linspaceAt`. -/
theorem getElem_histEdges {first last : Float} {n : Nat} {edges : Array Float}
    (h : histEdges first last n = some edges) (i : Nat) (hi : i < edges.size) :
    edges[i] = linspaceAt first last (n + 1) true i := by
  obtain ⟨rfl, -⟩ := (histEdges_eq_some_iff first last n edges).1 h
  have hs : (linspace first last (n + 1)).shape = [n + 1] := by simp
  rw [getElem_toArray_of_shape_eq hs, getElem_linspace]
  rfl

/-- `histCounts` has one count per bin. -/
theorem size_histCounts (edges : Array Float) (first last denom : Float) (n : Nat) (xs : List Float) :
    (histCounts edges first last denom n xs).size = n := by
  simp [histCounts, size_counts]

/-- Entry `i` of `histCounts` is the number of entries in `[first, last]` whose bin (`histBin`) is
`i`. -/
theorem getElem_histCounts (edges : Array Float) (first last denom : Float) (n : Nat)
    (xs : List Float) (i : Nat) (hi : i < (histCounts edges first last denom n xs).size) :
    (histCounts edges first last denom n xs)[i] =
      xs.countP fun x => (first ≤ x && x ≤ last) && histBin edges first denom n x == i := by
  simp only [histCounts]
  rw [getElem_counts, List.count_eq_countP, List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro x _
  simp [Function.comp, Bool.and_comm]

/-- The counts of `histCounts` sum to the number of entries in `[first, last]` with a bin below `n`.
-/
theorem sum_histCounts (edges : Array Float) (first last denom : Float) (n : Nat) (xs : List Float) :
    (histCounts edges first last denom n xs).toList.sum =
      xs.countP fun x => (first ≤ x && x ≤ last) && decide (histBin edges first denom n x < n) := by
  simp only [histCounts]
  rw [sum_counts, List.countP_map, List.countP_filter]
  apply List.countP_congr
  intro x _
  simp [Function.comp, Bool.and_comm]

/-- The blocks of `65536` pairs (entry, weight) of `histWeighted`, in order. -/
@[expose] def histBlocks (ps : List (Float × Float)) : List (List (Float × Float)) :=
  (List.range ((ps.length + 65535) / 65536)).map fun i => (ps.drop (i * 65536)).take 65536

/-- The sum, from `0` and in order, of the weights of the pairs (entry, weight) of the block `blk`
whose entry is in `[first, last]` with bin `i`. -/
@[expose] def histBlockSum (edges : Array Float) (first last denom : Float) (n i : Nat)
    (blk : List (Float × Float)) : Float :=
  ((blk.filter fun p => (first ≤ p.1 && p.1 ≤ last) && histBin edges first denom n p.1 == i).map
    (·.2)).foldl (· + ·) 0

/-- A fold whose steps all give arrays of size `n`, from an array of size `n`, has size `n`. -/
theorem size_foldl_of_size_eq {β γ : Type} {n : Nat} (xs : List β) (step : Array γ → β → Array γ)
    (h : ∀ acc b, (step acc b).size = n) (init : Array γ) (hi : init.size = n) :
    (xs.foldl step init).size = n := by
  induction xs generalizing init with
  | nil => exact hi
  | cons b xs ih => rw [List.foldl_cons]; exact ih _ (h _ _)

/-- `histWeighted` has one weighted count per bin. -/
theorem size_histWeighted (edges : Array Float) (first last denom : Float) (n : Nat)
    (xs ws : List Float) : (histWeighted edges first last denom n xs ws).size = n := by
  simp only [histWeighted]
  exact size_foldl_of_size_eq _ _ (fun _ _ => by simp) _ (by simp)

/-- Entry `i` of `histWeighted` is the sum, over the blocks of `65536` pairs (entry, weight) and from
`0`, of the sums of each block (`histBlockSum`): the weights of the entries in `[first, last]` with
bin `i`, from `0` and in order. -/
theorem getElem_histWeighted (edges : Array Float) (first last denom : Float) (n : Nat)
    (xs ws : List Float) (i : Nat) (hi : i < (histWeighted edges first last denom n xs ws).size) :
    (histWeighted edges first last denom n xs ws)[i] =
      (histBlocks (xs.zip ws)).foldl (fun acc blk => acc + histBlockSum edges first last denom n i blk)
        0 := by
  have hi' : i < n := by rwa [size_histWeighted] at hi
  let step := fun (acc : Array Float) (blk : List (Float × Float)) =>
    let kept := blk.filter fun p => first ≤ p.1 && p.1 ≤ last
    let w := weightedCounts (kept.map fun p => (histBin edges first denom n p.1, p.2)) n
    (Array.range n).map fun i => acc.getD i 0 + w.getD i 0
  have e : histWeighted edges first last denom n xs ws =
      (histBlocks (xs.zip ws)).foldl step (Array.replicate n 0) := rfl
  have key : ∀ (blocks : List (List (Float × Float))) (acc : Array Float) (ha : acc.size = n),
      (blocks.foldl step acc)[i]'(by
        rw [size_foldl_of_size_eq _ _ (fun _ _ => by simp [step]) _ ha]; exact hi') =
        blocks.foldl (fun a blk => a + histBlockSum edges first last denom n i blk)
          (acc[i]'(by lia)) := by
    intro blocks
    induction blocks with
    | nil => intro acc ha; rfl
    | cons blk blocks ih =>
      intro acc ha
      simp only [List.foldl_cons]
      rw [ih _ (by simp [step])]
      congr 1
      simp only [step, Array.getElem_map, Array.getElem_range]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by lia), Option.getD_some]
      congr 1
      have hw : i < (weightedCounts ((blk.filter fun p => first ≤ p.1 && p.1 ≤ last).map
          fun p => (histBin edges first denom n p.1, p.2)) n).size := by
        rw [weightedCounts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..)]; simpa
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw, Option.getD_some,
        getElem_weightedCounts, histBlockSum, List.filter_map, List.map_map, List.filter_filter]
      congr 2
      apply List.filter_congr
      intro p _
      simp [Function.comp, Bool.and_comm]
  rw [getElem_congr_coll e, key _ _ (by simp)]
  simp

/-- `histogramOf` succeeds exactly when `histEdges` does. -/
theorem isSome_histogramOf_iff (xs : List Float) (outer : Float × Float × Float) (n : Nat) :
    (histogramOf xs outer n).isSome ↔ (histEdges outer.1 outer.2.1 n).isSome := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramOf
  cases h : histEdges first last n <;> simp [h]

/-- The edges of `histogramOf` are those of `histEdges`. -/
theorem histEdges_of_histogramOf {xs : List Float} {outer : Float × Float × Float} {n : Nat}
    {r : NDArray Nat × NDArray Float} (h : histogramOf xs outer n = some r) :
    histEdges outer.1 outer.2.1 n = some r.2.toArray := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramOf at h
  cases he : histEdges first last n with
  | none => simp [he] at h
  | some edges =>
    simp only [he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp

/-- Entry `i` of the counts of `histogramOf` is the number of entries in `[first, last]` whose bin
(`histBin`, with the edges of the result) is `i`. -/
theorem getElem_histogramOf_fst {xs : List Float} {outer : Float × Float × Float} {n : Nat}
    {r : NDArray Nat × NDArray Float} (h : histogramOf xs outer n = some r) (i : Nat)
    (hi : InBounds [i] r.1.shape) :
    r.1[[i]] = xs.countP fun x => (outer.1 ≤ x && x ≤ outer.2.1) &&
      histBin r.2.toArray outer.1 outer.2.2 n x == i := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramOf at h
  cases he : histEdges first last n with
  | none => simp [he] at h
  | some edges =>
    simp only [he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [getElem_ofArray, toArray_ofArray]
    rw [_root_.getElem_congr_idx (show flatIndex [(histCounts edges first last denom n xs).size]
      [i] = i by simp [flatIndex])]
    exact getElem_histCounts ..

/-- The counts of `histogramOf` sum to the number of entries in `[first, last]` with a bin below
`n`. -/
theorem sum_histogramOf_fst {xs : List Float} {outer : Float × Float × Float} {n : Nat}
    {r : NDArray Nat × NDArray Float} (h : histogramOf xs outer n = some r) :
    r.1.toList.sum = xs.countP fun x => (outer.1 ≤ x && x ≤ outer.2.1) &&
      decide (histBin r.2.toArray outer.1 outer.2.2 n x < n) := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramOf at h
  cases he : histEdges first last n with
  | none => simp [he] at h
  | some edges =>
    simp only [he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [toList, toArray_ofArray]
    exact sum_histCounts ..

/-- `histogramWeightedOf` succeeds exactly when `histEdges` does. -/
theorem isSome_histogramWeightedOf_iff (xs ws : List Float) (outer : Float × Float × Float)
    (n : Nat) : (histogramWeightedOf xs ws outer n).isSome ↔ (histEdges outer.1 outer.2.1 n).isSome := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramWeightedOf
  cases h : histEdges first last n <;> simp [h]

/-- `histogramWeightedOf` with `n` bins: `n` weighted counts and the `n + 1` edges of `histEdges`. -/
theorem histogramWeightedOf_spec {xs ws : List Float} {outer : Float × Float × Float} {n : Nat}
    {r : NDArray Float × NDArray Float} (h : histogramWeightedOf xs ws outer n = some r) :
    histEdges outer.1 outer.2.1 n = some r.2.toArray ∧ r.1.shape = [n] ∧ r.2.shape = [n + 1] := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramWeightedOf at h
  cases he : histEdges first last n with
  | none => simp [he] at h
  | some edges =>
    simp only [he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [size_histWeighted, size_histEdges he]

/-- Entry `i` of the weighted counts of `histogramWeightedOf` is the sum, by blocks of `65536`
entries as in NumPy, of the weights of the entries in `[first, last]` whose bin is `i`
(`getElem_histWeighted`). -/
theorem getElem_histogramWeightedOf_fst {xs ws : List Float} {outer : Float × Float × Float}
    {n : Nat} {r : NDArray Float × NDArray Float} (h : histogramWeightedOf xs ws outer n = some r)
    (i : Nat) (hi : InBounds [i] r.1.shape) :
    r.1[[i]] = (histBlocks (xs.zip ws)).foldl
      (fun acc blk => acc + histBlockSum r.2.toArray outer.1 outer.2.1 outer.2.2 n i blk) 0 := by
  obtain ⟨first, last, denom⟩ := outer
  unfold histogramWeightedOf at h
  cases he : histEdges first last n with
  | none => simp [he] at h
  | some edges =>
    simp only [he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [getElem_ofArray, toArray_ofArray]
    rw [_root_.getElem_congr_idx (show flatIndex
      [(histWeighted edges first last denom n xs ws).size] [i] = i by simp [flatIndex])]
    exact getElem_histWeighted ..

/-- `histogram?` fails without bins; otherwise it is `histogramOf` from the outer edges of
`histOuterFloat`. -/
theorem histogram?_eq (a : NDArray Float) (n : Nat) (range : Option (Float × Float)) :
    a.histogram? n range = if n = 0 then none
      else (histOuterFloat a range).bind fun outer => histogramOf a.toList outer n := by
  by_cases hn : n = 0 <;> simp [histogram?, hn]

/-- `histogram?` succeeds exactly when there are bins, the outer edges are valid
(`histOuterFloat`) and the edges are increasing (`histEdges`). -/
theorem isSome_histogram?_iff (a : NDArray Float) (n : Nat) (range : Option (Float × Float)) :
    (a.histogram? n range).isSome ↔ n ≠ 0 ∧ ∃ outer, histOuterFloat a range = some outer ∧
      (histEdges outer.1 outer.2.1 n).isSome := by
  rw [histogram?_eq]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases ho : histOuterFloat a range with
    | none => simp
    | some outer => simp [isSome_histogramOf_iff]

/-- The outer edges of `histogram?` with a range `(f, l)`: none unless `f ≤ l` (as NumPy's check
`f > l`) and both are finite; widened by `0.5` on each side when they are equal. -/
theorem histOuterFloat_some (a : NDArray Float) (f l : Float) :
    histOuterFloat a (some (f, l)) = if f > l then none
      else if !(f.isFinite && l.isFinite) then none
      else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f) := by
  rfl

/-- The outer edges of `histogram?` without a range, for an empty array: `0` and `1`. -/
theorem histOuterFloat_none_of_size_eq_zero (a : NDArray Float) (h : a.toArray.size = 0) :
    histOuterFloat a none = some (0, 1, 1) := by
  simp [histOuterFloat, h]

/-- The outer edges of `histogram?` without a range, for a nonempty array: those of the range from the
minimum to the maximum of the entries (`min?` and `max?`, which propagate NaNs). -/
theorem histOuterFloat_none_of_size_ne_zero (a : NDArray Float) (h : a.toArray.size ≠ 0) :
    histOuterFloat a none = (a.min? none).bind fun mn => (a.max? none).bind fun mx =>
      if !((mn.toArray.getD 0 0).isFinite && (mx.toArray.getD 0 0).isFinite) then none
      else if mn.toArray.getD 0 0 == mx.toArray.getD 0 0 then
        some (mn.toArray.getD 0 0 - 0.5, mx.toArray.getD 0 0 + 0.5,
          (mx.toArray.getD 0 0 + 0.5) - (mn.toArray.getD 0 0 - 0.5))
      else some (mn.toArray.getD 0 0, mx.toArray.getD 0 0,
        mx.toArray.getD 0 0 - mn.toArray.getD 0 0) := by
  simp only [histOuterFloat, h, ↓reduceIte]
  rfl

/-- `histogramInt?` fails without bins; otherwise it is `histogramOf` of the entries as `float64`,
from the outer edges of `histOuterInt`. -/
theorem histogramInt?_eq [AsType α Float] (a : NDArray α) (toInt : α → Int) (n : Nat)
    (range : Option (Float × Float)) :
    a.histogramInt? toInt n range = if n = 0 then none
      else (histOuterInt (a.toList.map toInt) range).bind fun outer =>
        histogramOf (a.toList.map AsType.cast) outer n := by
  by_cases hn : n = 0 <;> simp [histogramInt?, hn]

/-- `histogramInt?` succeeds exactly when there are bins, the outer edges are valid (`histOuterInt`)
and the edges are increasing (`histEdges`). -/
theorem isSome_histogramInt?_iff [AsType α Float] (a : NDArray α) (toInt : α → Int) (n : Nat)
    (range : Option (Float × Float)) :
    (a.histogramInt? toInt n range).isSome ↔ n ≠ 0 ∧ ∃ outer,
      histOuterInt (a.toList.map toInt) range = some outer ∧ (histEdges outer.1 outer.2.1 n).isSome := by
  rw [histogramInt?_eq]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases ho : histOuterInt (a.toList.map toInt) range with
    | none => simp
    | some outer => simp [isSome_histogramOf_iff]

/-- The outer edges of `histogramInt?` with a range `(f, l)`: none unless `f ≤ l` and both are
finite; widened by `0.5` on each side when they are equal. -/
theorem histOuterInt_some (vs : List Int) (f l : Float) :
    histOuterInt vs (some (f, l)) = if f > l || !(f.isFinite && l.isFinite) then none
      else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f) := by
  rfl

/-- The fold of `histOuterInt` that computes the minimum. -/
theorem foldl_minInt_spec (rest : List Int) : ∀ v : Int,
    rest.foldl (fun a b => if b < a then b else a) v ∈ v :: rest ∧
      ∀ w ∈ v :: rest, rest.foldl (fun a b => if b < a then b else a) v ≤ w := by
  induction rest with
  | nil => intro v; simp
  | cons u rest ih =>
    intro v
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if u < v then u else v)
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons] at h1 ⊢
      by_cases huv : u < v
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · exact h2 w (List.mem_cons_of_mem _ hw)

/-- The fold of `histOuterInt` that computes the maximum. -/
theorem foldl_maxInt_spec (rest : List Int) : ∀ v : Int,
    rest.foldl (fun a b => if a < b then b else a) v ∈ v :: rest ∧
      ∀ w ∈ v :: rest, w ≤ rest.foldl (fun a b => if a < b then b else a) v := by
  induction rest with
  | nil => intro v; simp
  | cons u rest ih =>
    intro v
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (if v < u then u else v)
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons] at h1 ⊢
      by_cases huv : v < u
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · simp only [huv, ↓reduceIte] at h1 ⊢
        rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · have := h2 _ List.mem_cons_self; split at this <;> lia
      · exact h2 w (List.mem_cons_of_mem _ hw)

/-- The outer edges of `histogramInt?` without a range, for no entries: `0` and `1`. -/
theorem histOuterInt_nil : histOuterInt [] none = some (0, 1, 1) := by
  rfl

/-- The outer edges of `histogramInt?` without a range, for nonempty entries: from their minimum `mn`
to their maximum `mx` (widened by `0.5` when they are equal), with the width `mx - mn` computed
exactly as an integer before its conversion to `float64`. -/
theorem histOuterInt_none_of_ne_nil {vs : List Int} (hv : vs ≠ []) :
    ∃ mn ∈ vs, ∃ mx ∈ vs, (∀ w ∈ vs, mn ≤ w ∧ w ≤ mx) ∧
      histOuterInt vs none = if mn = mx then some (Float.ofInt mn - 0.5, Float.ofInt mx + 0.5,
        (Float.ofInt mx + 0.5) - (Float.ofInt mn - 0.5))
      else some (Float.ofInt mn, Float.ofInt mx, Float.ofNat (mx - mn).toNat) := by
  obtain ⟨v, rest, rfl⟩ : ∃ v rest, vs = v :: rest := by
    cases vs with
    | nil => exact absurd rfl hv
    | cons v rest => exact ⟨v, rest, rfl⟩
  obtain ⟨h1, h2⟩ := foldl_minInt_spec rest v
  obtain ⟨h3, h4⟩ := foldl_maxInt_spec rest v
  exact ⟨_, h1, _, h3, fun w hw => ⟨h2 w hw, h4 w hw⟩, rfl⟩

/-! ### The bin of an entry -/

/-- The estimate of the bin of `x` in `histBin`, before its corrections by comparison with the
edges: `(x - first) / denom * n` rounded down (by `Float.toUInt64`), `n` moved to the last bin. -/
@[expose] def histEstimate (first denom : Float) (n : Nat) (x : Float) : Nat :=
  let i := (((x - first) / denom) * Float.ofNat n).toUInt64.toNat
  if i = n then n - 1 else i

/-- `histBin` corrects the estimate `histEstimate` by comparing `x` with the edges, as NumPy does:
down by one if `x` is below the edge of the estimate, then up by one if `x` is at least the next
edge, except in the last bin. -/
theorem histBin_eq (edges : Array Float) (first denom : Float) (n : Nat) (x : Float) :
    histBin edges first denom n x =
      let i := histEstimate first denom n x
      let i := if x < edges.getD i 0 then i - 1 else i
      if x ≥ edges.getD (i + 1) 0 && i ≠ n - 1 then i + 1 else i := by
  rfl

/-- The corrections of `histBin` find the bin `j` of `x` when the estimate is within one of it. The
bin `j` is given by comparisons: `x` is at least the edges up to `j` and below the edges after `j`,
except the last edge (the last bin is closed). The comparisons must be consistent (`e ≤ x` and
`x < e` do not both hold), which is the case for floats.

Whether the estimate is within one of `j` depends on floating-point arithmetic, which these theorems
do not assume: by comparisons alone, `histBin` does not always find the bin of `x`. -/
theorem histBin_eq_of_near {edges : Array Float} {first denom : Float} {n : Nat} {x : Float}
    {j : Nat} (hj : j < n) (hn : edges.size = n + 1)
    (hle : ∀ k (hk : k ≤ j), edges[k]'(by lia) ≤ x ∧ ¬ x < edges[k]'(by lia))
    (hgt : ∀ k, j < k → ∀ (hk : k < n), x < edges[k]'(by lia) ∧ ¬ edges[k]'(by lia) ≤ x)
    (hest : j ≤ histEstimate first denom n x + 1 ∧ histEstimate first denom n x ≤ j + 1) :
    histBin edges first denom n x = j := by
  have hgetD : ∀ k (hk : k < edges.size), edges.getD k 0 = edges[k] := by
    intro k hk
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
  have hne : histEstimate first denom n x ≠ n := by
    simp only [histEstimate]
    split <;> lia
  rw [histBin_eq]
  generalize histEstimate first denom n x = e at hest hne
  -- the first correction gives `i2`
  have hi2 : (if x < edges.getD e 0 then e - 1 else e) = if e = j + 1 then j else e := by
    by_cases he : e = j + 1
    · subst he
      have := (hgt (j + 1) (by lia) (by lia)).1
      simp only [hgetD (j + 1) (by lia), this, ↓reduceIte]
      lia
    · have hej : e ≤ j := by lia
      have := (hle e hej).2
      simp only [hgetD e (by lia), this, ↓reduceIte, he]
  simp only [hi2]
  by_cases he : e = j + 1
  · simp only [he, ↓reduceIte]
    by_cases hl : j = n - 1
    · simp [hl]
    · have := (hgt (j + 1) (by lia) (by lia)).2
      simp only [hgetD (j + 1) (by lia), ge_iff_le, this, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
  · simp only [he, ↓reduceIte]
    by_cases hej : e = j
    · subst hej
      by_cases hl : e = n - 1
      · simp [hl]
      · have := (hgt (e + 1) (by lia) (by lia)).2
        simp only [hgetD (e + 1) (by lia), ge_iff_le, this, decide_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
    · have he' : e + 1 = j := by lia
      have := (hle j (Nat.le_refl _)).1
      have hl : e ≠ n - 1 := by lia
      simp only [he', hgetD j (by lia), ge_iff_le, this, decide_true, ne_eq, hl,
        not_false_eq_true, Bool.and_self, ↓reduceIte]

end NDArray

end Numeric
