/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Search
import all Numeric.NDArray.Search
public import Numeric.Spec.NDArray.Sort
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Sort

/-!
# Properties of `Numeric.NDArray.Search`

The theorems about the definitions of `Numeric.NDArray.Search`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Search`.
-/

public section


universe u v

namespace Numeric

open Shape

/-! ### Bisection -/

section Bisect

variable {α : Type u}

theorem bisect_spec {xs : Array α} {q : α → Bool} (hq : IsPrefixPred xs q) (lo hi : Nat)
    (hhi : hi ≤ xs.size) (hlo : lo ≤ hi) :
    lo ≤ bisect xs q lo hi hhi ∧ bisect xs q lo hi hhi ≤ hi ∧
      (∀ k (hk : k < xs.size), lo ≤ k → k < bisect xs q lo hi hhi → q xs[k]) ∧
      (∀ k (hk : k < xs.size), bisect xs q lo hi hhi ≤ k → k < hi → q xs[k] = false) := by
  induction lo, hi, hhi using bisect.induct xs q with
  | case1 lo hi hhi h hmid ih =>
    rw [bisect]; simp only [h, hmid, ↓reduceDIte, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := ih (by lia)
    refine ⟨by lia, h2, fun k hk hlok hkr => ?_, h4⟩
    by_cases hk' : k ≤ (lo + hi) / 2
    · exact hq k _ hk _ hk' hmid
    · exact h3 k hk (by lia) hkr
  | case2 lo hi hhi h hmid ih =>
    rw [bisect]; simp only [h, hmid, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := ih (by lia)
    refine ⟨h1, by lia, h3, fun k hk hrk hkh => ?_⟩
    by_cases hk' : k < (lo + hi) / 2
    · exact h4 k hk hrk hk'
    · cases hqk : q xs[k]
      · rfl
      · exact absurd (hq _ k _ hk (by lia) hqk) hmid
  | case3 lo hi hhi h =>
    rw [bisect]; simp only [h, ↓reduceDIte]
    exact ⟨Nat.le_refl _, hlo, fun k _ h1 h2 => by lia, fun k _ h1 h2 => by lia⟩

theorem countP_eq_of_prefix {xs : List α} {q : α → Bool} {r : Nat} (hr : r ≤ xs.length)
    (h1 : ∀ k (hk : k < xs.length), k < r → q xs[k]) (h2 : ∀ k (hk : k < xs.length), r ≤ k → q xs[k] = false) :
    xs.countP q = r := by
  rw [← List.take_append_drop r xs, List.countP_append, List.countP_eq_length.2, List.countP_eq_zero.2]
  · simp; lia
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_drop]
    simp only [List.length_drop] at hk
    simp [h2 (r + k) (by lia) (by lia)]
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [List.getElem_take]
    simp only [List.length_take] at hk
    exact h1 k (by lia) (by lia)

/-- When `q` holds on a prefix of `xs`, bisection finds the length of the prefix: the number of entries
for which `q` holds. -/
theorem bisect_eq_countP {xs : Array α} {q : α → Bool} (hq : IsPrefixPred xs q) :
    bisect xs q 0 xs.size (Nat.le_refl _) = xs.toList.countP q := by
  obtain ⟨-, h2, h3, h4⟩ := bisect_spec hq 0 xs.size (Nat.le_refl _) (Nat.zero_le _)
  refine (countP_eq_of_prefix (by simpa using h2) (fun k hk hkr => ?_) (fun k hk hrk => ?_)).symm
  · have := h3 k (by simpa using hk) (Nat.zero_le _) hkr
    simpa using this
  · have := h4 k (by simpa using hk) hrk (by simpa using hk)
    simpa using this

/-- On a list sorted for a transitive comparison `le`, the entries before which `v` goes (those below
it, or those not above it if `right`) form a prefix. -/
theorem isPrefixPred_of_sorted {xs : Array α} {le : α → α → Bool}
    (trans : ∀ a b c : α, le a b → le b c → le a c) (hs : xs.toList.Pairwise fun a b => le a b)
    (v : α) (right : Bool) :
    IsPrefixPred xs fun e => if right then le e v else !le v e := by
  intro i k hi hk hik hqk
  rcases Nat.lt_or_eq_of_le hik with hlt | rfl
  · have hle : le xs[i] xs[k] := by
      have := List.pairwise_iff_getElem.1 hs i k (by simpa using hi) (by simpa using hk) hlt
      simpa using this
    cases right
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_eq_eq_not, Bool.not_true] at hqk ⊢
      cases hvi : le v xs[i]
      · rfl
      · exact absurd (trans _ _ _ hvi hle) (by simp [hqk])
    · simp only [↓reduceIte] at hqk ⊢
      exact trans _ _ _ hle hqk
  · exact hqk

end Bisect

/-! ### `searchsorted` -/

namespace NDArray

variable {α : Type u} [Storage α]

variable (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool)

@[simp] theorem shape_searchsortedBy : (searchsortedBy le x1 x2 right).shape = x2.shape := by rfl

theorem bisect_congr {α : Type u} {xs : Array α} {q : α → Bool} {lo hi hi' : Nat} (h : hi = hi')
    (hh : hi ≤ xs.size) (hh' : hi' ≤ xs.size) : bisect xs q lo hi hh = bisect xs q lo hi' hh' := by
  subst h; rfl

theorem bisectBuf_eq {α : Type u} [Storage α] (b : Storage.Buf α) (q : α → Bool) (lo hi : Nat)
    (hhi : hi ≤ Storage.size b) :
    Storage.bisectBuf b q lo hi hhi =
      bisect (Storage.toArray b) q lo hi (by rw [← Storage.size_eq]; exact hhi) := by
  fun_induction Storage.bisectBuf b q lo hi hhi with
  | case1 lo hi hhi h hq ih => rw [bisect]; simp_all
  | case2 lo hi hhi h hq ih => rw [bisect]; simp_all
  | case3 lo hi hhi h => rw [bisect]; simp only [h, ↓reduceDIte]

theorem getElem_searchsortedBy (j : List Nat) (hj : InBounds j (searchsortedBy le x1 x2 right).shape) :
    (searchsortedBy le x1 x2 right)[j] =
      bisect x1.toArray (fun e => if right then le e x2[j] else !le x2[j] e) 0 x1.toArray.size
        (Nat.le_refl _) := by
  refine (getElem_map _ x2 j hj).trans ?_
  cases right <;> simp only [Bool.false_eq_true, ↓reduceIte, bisectBuf_eq] <;>
    exact bisect_congr (Storage.size_eq x1.buf) _ _

/-- When the entries of `x1` are sorted for a transitive comparison `le`, the entry of
`searchsortedBy` at `j` is the number of entries of `x1` below `x2[j]` (those `e` with
`¬ le x2[j] e`), or not above it if `right` (those `e` with `le e x2[j]`). -/
theorem searchsortedBy_eq_countP (trans : ∀ a b c : α, le a b → le b c → le a c)
    (hs : x1.toList.Pairwise fun a b => le a b) (j : List Nat)
    (hj : InBounds j (searchsortedBy le x1 x2 right).shape) :
    (searchsortedBy le x1 x2 right)[j] =
      x1.toList.countP fun e => if right then le e x2[j] else !le x2[j] e := by
  rw [getElem_searchsortedBy, bisect_eq_countP (isPrefixPred_of_sorted trans hs _ right)]
  rfl

theorem searchsorted?_eq [SortOrder α] {x1 : NDArray α} (h : x1.ndim = 1) (x2 : NDArray α)
    (right : Bool) : searchsorted? x1 x2 right = some (searchsorted x1 x2 right) := by
  simp [searchsorted?, h]

end NDArray

/-! ### `nonzero` -/

namespace NDArray

variable {α : Type u} [Storage α]

/-- The 1-dimensional array with entries `xs`: its entry at `[k]` is `xs[k]`. -/
theorem getElem_ofList1 (xs : List α) (j : List Nat) (hj : InBounds j (ofList1 xs).shape) :
    (ofList1 xs)[j] = xs[j.headD 0]'(by
      match j, hj with
      | [k], hj => simpa [ofList1, ofArray1] using hj.1) := by
  match j, hj with
  | [k], hj => simp [ofList1, ofArray1, flatIndex]

@[simp] theorem shape_ofList1 (xs : List α) : (ofList1 xs).shape = [xs.length] := by
  simp [ofList1, ofArray1]

/-- The multi-indices of `nonzeroIndicesBy` come in row-major order. -/
theorem pairwise_nonzeroIndicesBy (p : α → Bool) (a : NDArray α) :
    (nonzeroIndicesBy p a).Pairwise fun i j => flatIndex a.shape i < flatIndex a.shape j := by
  have hz : a.toList.zipIdx.Pairwise fun x y => x.2 < y.2 := by
    have := List.pairwise_lt_range' (s := 0) (n := a.toList.length)
    rw [← List.zipIdx_map_snd, List.pairwise_map] at this
    exact this
  unfold nonzeroIndicesBy
  rw [List.pairwise_map]
  refine (hz.filter _).imp_of_mem fun {x y} hx hy hxy => ?_
  have hx' := (List.mem_zipIdx' (List.mem_filter.1 hx).1).1
  have hy' := (List.mem_zipIdx' (List.mem_filter.1 hy).1).1
  rw [flatIndex_unflattenIndex (by simpa using hx'), flatIndex_unflattenIndex (by simpa using hy')]
  exact hxy

@[simp] theorem length_nonzeroBy (p : α → Bool) (a : NDArray α) : (nonzeroBy p a).length = a.ndim := by
  simp [nonzeroBy]

theorem toList_positions (p : α → Bool) (b : Storage.Buf α) :
    (Storage.positions p b).toList =
      ((Storage.toArray b).toList.zipIdx.filter (p ·.1)).map (·.2) := by
  unfold Storage.positions
  rw [ufold_eq_fold]
  have hs := Storage.size_eq b
  refine fold_induction (n := Storage.size b) _ #[]
    (fun k (acc : Array Nat) => acc.toList =
      (((Storage.toArray b).toList.zipIdx.take k).filter (p ·.1)).map (·.2)) (by simp) ?_
    |>.trans ?_
  · intro k hk acc ih
    have hk' : k < (Storage.toArray b).toList.zipIdx.length := by simp; lia
    rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.filter_append,
      List.map_append, ← ih]
    simp only [List.getElem_zipIdx, Storage.get_eq', Array.getElem_toList]
    split <;> simp_all
  · rw [List.take_of_length_le (by simp; lia)]

/-- The coordinate along axis `d` of the multi-index of position `k` in the row-major order of `s`.
-/
theorem getD_unflattenIndex : {s : Shape} → {d k : Nat} → d < s.length → k < Shape.size s →
    (unflattenIndex s k).getD d 0 = k / Shape.size (s.drop (d + 1)) % s.getD d 0
  | n :: s, 0, k, _, hk => by
    have hs : 0 < Shape.size s := by
      rcases Nat.eq_zero_or_pos (Shape.size s) with h | h
      · simp [h] at hk
      · exact h
    simp only [unflattenIndex_cons, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
      List.getD_cons_zero]
    rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hs).2 (by simpa [size_cons] using hk))]
  | n :: s, d + 1, k, hd, hk => by
    have hs : 0 < Shape.size s := by
      rcases Nat.eq_zero_or_pos (Shape.size s) with h | h
      · simp [h] at hk
      · exact h
    have hd' : d < s.length := by simpa using hd
    simp only [unflattenIndex_cons, List.getD_cons_succ, List.drop_succ_cons]
    rw [getD_unflattenIndex hd' (Nat.mod_lt _ hs)]
    conv =>
      lhs; rw [size_eq_lanes hd', Nat.mul_comm, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]

theorem ofArrayLoop_eq (s : Shape) (xs : Array α) (h : xs.size = s.size) :
    ofArrayLoop s xs h = ofArray s xs h := by
  rw [ext_iff']
  refine ⟨rfl, ?_⟩
  rw [toArray_ofArray]
  simp [ofArrayLoop, toArray]

theorem ofArrayMap_eq {β : Type v} (f : β → α) (xs : Array β) :
    ofArrayMap f xs = ofArrayLoop [(xs.map f).size] (xs.map f) (by simp) := by
  rw [ext_iff']
  refine ⟨by simp [ofArrayMap, ofArrayLoop], ?_⟩
  simp only [ofArrayMap, ofArrayLoop, toArray, Storage.toArray_ofFn]
  apply Array.ext (by simp)
  intro i h1 h2
  simp

theorem getElem_nonzeroBy (p : α → Bool) (a : NDArray α) (d : Nat) (hd : d < (nonzeroBy p a).length) :
    (nonzeroBy p a)[d] = ofList1 ((nonzeroIndicesBy p a).map (·.getD d 0)) := by
  have hd' : d < a.shape.length := by simpa [nonzeroBy, ndim] using hd
  simp only [nonzeroBy, List.getElem_map, List.getElem_range, ofList1, ofArrayMap_eq,
    ofArrayLoop_eq,
    ofArray1]
  have e : ((Storage.positions p a.buf).map fun k =>
      k / Shape.size (a.shape.drop (d + 1)) % a.shape.getD d 0) =
      ((nonzeroIndicesBy p a).map (·.getD d 0)).toArray := by
    apply Array.toList_inj.1
    rw [Array.toList_map, toList_positions, List.toList_toArray, nonzeroIndicesBy, List.map_map,
      List.map_map]
    apply List.map_congr_left
    intro x hx
    have hx' := (List.mem_zipIdx' (List.mem_filter.1 hx).1).1
    have hx'' : x.2 < Shape.size a.shape := by
      have := a.size_toArray; simp only [toArray] at this; simpa [this] using hx'
    simp only [Function.comp, getD_unflattenIndex hd' hx'']
  simp only [e]

theorem nonzero?_eq [Truthy α] {a : NDArray α} (h : a.ndim ≠ 0) : a.nonzero? = some a.nonzero := by
  simp [nonzero?, h]

/-! ### `count_nonzero` -/

theorem foldl_count_eq {β : Type u} (p : β → Bool) (l : List β) (n : Nat) :
    l.foldl (fun c x => if p x then c + 1 else c) n = n + l.countP p := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.countP_cons]
    split <;> lia

@[simp] theorem shape_countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.countNonzeroBy p m hm keepdims).shape = reduceShape m a.shape keepdims := by
  rw [countNonzeroBy, reduceFold_eq, shape_reduce]

/-- The entry of `countNonzeroBy` at `j` is the number of entries of the fiber of `j` for which `p`
holds. -/
theorem getElem_countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (j : List Nat) (hj : InBounds j (a.countNonzeroBy p m hm keepdims).shape) :
    (a.countNonzeroBy p m hm keepdims)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by rwa [shape_countNonzeroBy] at hj))).toList.countP p := by
  have e : a.countNonzeroBy p m hm keepdims =
      a.reduce (·.foldl (fun c x => if p x then c + 1 else c) 0) m hm keepdims := by
    rw [countNonzeroBy, reduceFold_eq]
  rw [getElem_congr_coll e]
  refine (getElem_reduce _ a m hm keepdims j _).trans ?_
  rw [foldl_eq, ← Array.foldl_toList, foldl_count_eq, Nat.zero_add]
  rfl

/-- `countNonzero?` succeeds on valid axes. -/
theorem countNonzero?_eq [Truthy α] {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.countNonzero? axis keepdims =
      some (a.countNonzeroBy Truthy.isNonzero m (length_axisMask hm) keepdims) := by
  simp only [countNonzero?]
  split
  · rename_i m' h; rw [hm] at h; cases h; rfl
  · rename_i h; rw [hm] at h; cases h

end NDArray

end Numeric
