/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Sort

/-!
# Searching

The array API's `searchsorted`, `nonzero` and `count_nonzero`.

* `searchsorted x1 x2` finds, by bisection, where each entry of `x2` would be inserted in the sorted
  1-dimensional array `x1`. `getElem_searchsorted` gives each entry as `bisect`, and, when `x1` is
  sorted for a transitive comparison, `searchsorted_eq_countP` says that it is the number of entries of
  `x1` before which the entry of `x2` goes: those below it (`side = left`), or not above it
  (`side = right`).
* `nonzero a` lists, for each axis, the coordinates of the nonzero entries of `a` in row-major order
  (`nonzeroIndices`, characterized by `mem_nonzeroIndices` and `pairwise_nonzeroIndices`).
* `countNonzero` counts the nonzero entries along some axes; it is a reduction (`Reduce.lean`).

Indices are natural numbers. NumPy returns them as `int64` arrays.

Which entries are nonzero is given by the class `Truthy`: NumPy's truth value of numbers, for which
NaN is nonzero and `-0.0` is zero.
-/

@[expose] public section

universe u

namespace Numeric

open Shape

/-! ### Bisection -/

section Bisect

variable {α : Type u}

/-- The first position `k` in `[lo, hi)` such that `q xs[k]` is false, found by bisection: `hi` if
there is none. When `q` holds on a prefix of `xs` and fails after it, this is the length of the
prefix (`bisect_spec`). -/
def bisect (xs : Array α) (q : α → Bool) (lo hi : Nat) (hhi : hi ≤ xs.size) : Nat :=
  if h : lo < hi then
    if q (xs[(lo + hi) / 2]'(by lia)) then bisect xs q ((lo + hi) / 2 + 1) hi hhi
    else bisect xs q lo ((lo + hi) / 2) (by lia)
  else lo
termination_by hi - lo

/-- `q` holds on a prefix of `xs` and fails after it. -/
def IsPrefixPred (xs : Array α) (q : α → Bool) : Prop :=
  ∀ i k (hi : i < xs.size) (hk : k < xs.size), i ≤ k → q xs[k] → q xs[i]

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

/-- The positions at which the entries of `x2` would be inserted in `x1`, sorted for the comparison
`le`, to keep it sorted: before the first entry not below them (`right = false`, NumPy's
`side='left'`) or after the last entry not above them (`right = true`). The entries of `x1` are
taken in row-major order. When `x1` is not sorted, the result is that of the bisection, which need
not be NumPy's (NumPy's bisection starts from the result for the previous entry of `x2`). -/
def searchsortedBy (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool := false) : NDArray Nat :=
  let xs := x1.toArray
  x2.map fun v => bisect xs (fun e => if right then le e v else !le v e) 0 xs.size (Nat.le_refl _)

variable (le : α → α → Bool) (x1 x2 : NDArray α) (right : Bool)

@[simp] theorem shape_searchsortedBy : (searchsortedBy le x1 x2 right).shape = x2.shape := rfl

theorem getElem_searchsortedBy (j : List Nat) (hj : InBounds j (searchsortedBy le x1 x2 right).shape) :
    (searchsortedBy le x1 x2 right)[j] =
      bisect x1.toArray (fun e => if right then le e x2[j] else !le x2[j] e) 0 x1.toArray.size
        (Nat.le_refl _) :=
  getElem_map _ x2 j hj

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

/-- `searchsorted` in NumPy's ascending order, in which NaNs come last. -/
def searchsorted [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : NDArray Nat :=
  searchsortedBy SortOrder.le x1 x2 right

/-- `searchsorted` as in the array API: `x1` must be 1-dimensional, as NumPy requires. -/
def searchsorted? [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : Option (NDArray Nat) :=
  if x1.ndim = 1 then some (searchsorted x1 x2 right) else none

theorem searchsorted?_eq [SortOrder α] {x1 : NDArray α} (h : x1.ndim = 1) (x2 : NDArray α)
    (right : Bool) : searchsorted? x1 x2 right = some (searchsorted x1 x2 right) := by
  simp [searchsorted?, h]

/-- `searchsorted` as in NumPy. Panics unless `x1` is 1-dimensional. -/
def searchsorted! [SortOrder α] (x1 x2 : NDArray α) (right : Bool := false) : NDArray Nat :=
  getOrPanic (searchsorted? x1 x2 right) "searchsorted: x1 must be 1-dimensional"

end NDArray

/-! ### Truth values -/

/-- NumPy's truth value of the entries of an array: an entry is nonzero when it is not `0` (for
floats, not `0.0` or `-0.0`; NaN is nonzero), or when it is `true`. -/
class Truthy (α : Type u) where
  /-- Whether an entry is nonzero. -/
  isNonzero : α → Bool

instance : Truthy Bool := ⟨id⟩
instance : Truthy Float := ⟨(· != 0)⟩
instance : Truthy Float32 := ⟨(· != 0)⟩
instance : Truthy Nat := ⟨(· != 0)⟩
instance : Truthy Int := ⟨(· != 0)⟩
instance : Truthy Int8 := ⟨(· != 0)⟩
instance : Truthy Int16 := ⟨(· != 0)⟩
instance : Truthy Int32 := ⟨(· != 0)⟩
instance : Truthy Int64 := ⟨(· != 0)⟩
instance : Truthy UInt8 := ⟨(· != 0)⟩
instance : Truthy UInt16 := ⟨(· != 0)⟩
instance : Truthy UInt32 := ⟨(· != 0)⟩
instance : Truthy UInt64 := ⟨(· != 0)⟩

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

/-- The multi-indices of the entries of `a` for which `p` holds, in row-major order
(`mem_nonzeroIndicesBy`, `pairwise_nonzeroIndicesBy`). -/
def nonzeroIndicesBy (p : α → Bool) (a : NDArray α) : List (List Nat) :=
  (a.toList.zipIdx.filter (p ·.1)).map (unflattenIndex a.shape ·.2)

theorem mem_nonzeroIndicesBy (p : α → Bool) (a : NDArray α) {i : List Nat} :
    i ∈ nonzeroIndicesBy p a ↔ ∃ h : InBounds i a.shape, p a[i] = true := by
  simp only [nonzeroIndicesBy, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨x, k⟩, ⟨hmem, hp⟩, rfl⟩
    obtain ⟨hk, hx⟩ := List.mem_zipIdx' hmem
    have hk' : k < a.shape.size := by simpa using hk
    refine ⟨inBounds_unflattenIndex hk', ?_⟩
    rw [← getElem_toArray a k (by simpa using hk)]
    simp only [hx] at hp
    simpa [toList] using hp
  · rintro ⟨h, hp⟩
    refine ⟨(a.toList[flatIndex a.shape i]'(by simpa using flatIndex_lt h), flatIndex a.shape i),
      ⟨?_, ?_⟩, unflattenIndex_flatIndex h⟩
    · exact List.mem_iff_getElem.2 ⟨flatIndex a.shape i, by simpa using flatIndex_lt h, by simp⟩
    · simpa [toList, getElem_eq_toArray] using hp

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

/-- For each axis `d`, the 1-dimensional array of the coordinates along `d` of the entries of `a` for
which `p` holds, in row-major order. -/
def nonzeroBy (p : α → Bool) (a : NDArray α) : List (NDArray Nat) :=
  (List.range a.ndim).map fun d => ofList1 ((nonzeroIndicesBy p a).map (·.getD d 0))

@[simp] theorem length_nonzeroBy (p : α → Bool) (a : NDArray α) : (nonzeroBy p a).length = a.ndim := by
  simp [nonzeroBy]

theorem getElem_nonzeroBy (p : α → Bool) (a : NDArray α) (d : Nat) (hd : d < (nonzeroBy p a).length) :
    (nonzeroBy p a)[d] = ofList1 ((nonzeroIndicesBy p a).map (·.getD d 0)) := by
  simp [nonzeroBy]

/-- The coordinates of the nonzero entries of `a`, for each axis, as the array API's `nonzero`. -/
def nonzero [Truthy α] (a : NDArray α) : List (NDArray Nat) := nonzeroBy Truthy.isNonzero a

/-- `nonzero` as in NumPy, which rejects 0-dimensional arrays. -/
def nonzero? [Truthy α] (a : NDArray α) : Option (List (NDArray Nat)) :=
  if a.ndim = 0 then none else some a.nonzero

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

/-- The number of entries for which `p` holds along the axes where the mask `m` is `true`. -/
def countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool := false) : NDArray Nat :=
  a.reduce (fun f => f.foldl (fun c x => if p x then c + 1 else c) 0) m hm keepdims

@[simp] theorem shape_countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.countNonzeroBy p m hm keepdims).shape = reduceShape m a.shape keepdims :=
  shape_reduce ..

/-- The entry of `countNonzeroBy` at `j` is the number of entries of the fiber of `j` for which `p`
holds. -/
theorem getElem_countNonzeroBy (p : α → Bool) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (j : List Nat) (hj : InBounds j (a.countNonzeroBy p m hm keepdims).shape) :
    (a.countNonzeroBy p m hm keepdims)[j] =
      (a.fiber m hm (reduceKept m keepdims j)
        (inBounds_reduceKept (by rwa [shape_countNonzeroBy] at hj))).toList.countP p := by
  refine (getElem_reduce _ a m hm keepdims j hj).trans ?_
  rw [foldl_eq, ← Array.foldl_toList, foldl_count_eq, Nat.zero_add]
  rfl

/-- `count_nonzero` as in the array API: the number of nonzero entries along the axes `axis` (all of
them if `none`). Returns `none` for an axis out of range or repeated. -/
def countNonzero? [Truthy α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Option (NDArray Nat) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.countNonzeroBy Truthy.isNonzero m (length_axisMask h) keepdims)
  | none => none

/-- `countNonzero?` succeeds on valid axes. -/
theorem countNonzero?_eq [Truthy α] {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.countNonzero? axis keepdims =
      some (a.countNonzeroBy Truthy.isNonzero m (length_axisMask hm) keepdims) := by
  simp only [countNonzero?]
  split
  · rename_i m' h; rw [hm] at h; cases h; rfl
  · rename_i h; rw [hm] at h; cases h

/-- `count_nonzero` as in the array API. Panics for an axis out of range or repeated. -/
def countNonzero! [Truthy α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray Nat :=
  getOrPanic (a.countNonzero? axis keepdims) "count_nonzero: invalid axes"

end NDArray

end Numeric
