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

* `getElem_counts`: entry `v` of `counts` is the number of occurrences of `v`.
* `getElem_weightedCounts`: entry `v` of `weightedCounts` is the sum, from `0` and in order, of the
  weights of the occurrences of `v`.
* `bincount?_eq` and `getElem_ofArray_counts`: the entries of `bincount?` are these counts; `digitize?_increasing` and
  `digitize?_decreasing` reduce `digitize?` to `searchsorted`.
-/

public section

namespace Numeric

open Shape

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

namespace NDArray

variable {α : Type} [Storage α]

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

theorem digitize?_eq_none [SortOrder α] [AsType α Float] (x bins : NDArray α) (right : Bool)
    (hm : monotonicity (bins.toList.map AsType.cast) = 0) : x.digitize? bins right = none := by
  simp [digitize?, hm]


theorem size_counts (xs : List Nat) (len : Nat) : (counts xs len).size = len := by
  rw [counts, size_foldl_of_size _ _ (fun _ _ => Array.size_modify ..), Array.size_replicate]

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

end NDArray

end Numeric
