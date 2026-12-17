/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
public import Numeric.Spec.NDArray.Join
public import Numeric.Spec.FloatOrder
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Sorting

The array API's `sort` and `argsort` along an axis, with the arguments `descending` and `stable`.

A *lane* of an array along `axis` is the list of its entries whose coordinates outside `axis` are
fixed (`NDArray.lane`). `mapLanes f` applies a function `f` on lists to every lane, and its
specification is `lane_mapLanes`. Sorting sorts every lane with core's stable merge sort
`List.mergeSort`, and `argsort` lists the positions of the entries of every lane in that order
(`argsortList`) (`lane_sortBy`, `lane_argsortBy`). The comparison is a parameter
`le : α → α → Bool`; the theorems hold for every comparison, and those about the order of the result
assume, as core's lemmas on `mergeSort`, that it is transitive and total:

* `lane_sortBy_perm`: every lane of the result is a permutation of the lane of the input;
* `pairwise_lane_sortBy`: every lane of the result is sorted;
* `argsortList_perm`: every lane of `argsort` is a permutation of the positions of the lane;
* `getElem_sortBy_eq`: the entry of `sort` at `j` is the entry of the input at the position given
  by `argsort`, that is, `sort a = take_along_axis a (argsort a)`;
* `sublist_argsortList`: `argsort` is stable.

`SortOrder α` gives NumPy's orders, ascending and descending, used by `sort` and `argsort`. For
floats NaNs come last in both orders, as in NumPy. `LawfulSortOrder α` says that these orders are
total preorders: it provides the hypotheses of the theorems on the order of the results
(`pairwise_lane_sort`, `sublist_lane_argsort`). Its instances are the integer types, `Bool`, and the
floats `Float` and `Float32` (`LawfulSortOrder.ofFloat`): core defines the comparisons of floats
through a logical model, from which `Numeric.Spec.FloatOrder` proves that `≤` is transitive, and
total on the numbers that are not NaN; with NaNs last, the orders are then total preorders. So
sorting an array of floats sorts each lane, NaNs last, and `argsort` is stable.

The code does not build lists: `Storage.sortLanes` gathers the lanes one after the other in a
work buffer, runs on each of them the merge sort of `List.mergeSort` (the same splits and merges,
in place, with scratch space after the lanes: `Storage.sortSeg`), and scatters them back. Since
it makes the same comparisons as `List.mergeSort`, it gives the same result for every comparison,
transitive or not (`Storage.laneA_sortLanes`); `Storage.argsortLanes` sorts the positions of each
lane in the same way (`Storage.laneA_argsortLanes`). -/

public section

universe u v

namespace Numeric

open Shape

/-! ### Sort orders -/

/-- NumPy's sort orders on `α`, as Boolean comparisons: `le` for ascending sorts, `ge` for descending
sorts. Elements that compare both ways keep their order in a stable sort. -/
class SortOrder (α : Type u) where
  /-- The comparison of ascending sorts. -/
  le : α → α → Bool
  /-- The comparison of descending sorts. -/
  ge : α → α → Bool

namespace SortOrder

variable {α : Type u}

/-- The comparison of an ascending or a descending sort. -/
@[expose] def cmp [SortOrder α] (descending : Bool) : α → α → Bool := if descending then ge else le

/-- The sort orders of a type with a decidable order `≤`. -/
@[expose, reducible] def ofLE (α : Type u) [LE α] [DecidableLE α] : SortOrder α where
  le x y := decide (x ≤ y)
  ge x y := decide (y ≤ x)

/-- NumPy's sort orders on floats: NaNs come last, in both orders. -/
@[expose, reducible] def ofFloat (α : Type u) [LE α] [DecidableLE α] (isNaN : α → Bool) : SortOrder α where
  le x y := if isNaN x then isNaN y else isNaN y || decide (x ≤ y)
  ge x y := if isNaN x then isNaN y else isNaN y || decide (y ≤ x)

end SortOrder

instance : SortOrder Float := .ofFloat Float Float.isNaN
instance : SortOrder Float32 := .ofFloat Float32 Float32.isNaN
instance : SortOrder Nat := .ofLE Nat
instance : SortOrder Int := .ofLE Int
instance : SortOrder Int8 := .ofLE Int8
instance : SortOrder Int16 := .ofLE Int16
instance : SortOrder Int32 := .ofLE Int32
instance : SortOrder Int64 := .ofLE Int64
instance : SortOrder UInt8 := .ofLE UInt8
instance : SortOrder UInt16 := .ofLE UInt16
instance : SortOrder UInt32 := .ofLE UInt32
instance : SortOrder UInt64 := .ofLE UInt64

/-- `false` before `true`, as in NumPy. -/
instance : SortOrder Bool where
  le x y := !x || y
  ge x y := x || !y

/-- The sort orders of `α` are total preorders. These are the hypotheses of the theorems on the order
of sorted arrays. -/
class LawfulSortOrder (α : Type u) [SortOrder α] : Prop where
  le_trans : ∀ a b c : α, SortOrder.le a b → SortOrder.le b c → SortOrder.le a c
  le_total : ∀ a b : α, SortOrder.le a b || SortOrder.le b a
  ge_trans : ∀ a b c : α, SortOrder.ge a b → SortOrder.ge b c → SortOrder.ge a c
  ge_total : ∀ a b : α, SortOrder.ge a b || SortOrder.ge b a

namespace LawfulSortOrder

variable {α : Type u} [SortOrder α] [LawfulSortOrder α]

/-- A decidable linear preorder gives lawful sort orders. -/
theorem ofLE (α : Type u) [LE α] [DecidableLE α] [Std.IsLinearPreorder α] :
    @LawfulSortOrder α (SortOrder.ofLE α) := by
  letI := SortOrder.ofLE α
  refine ⟨fun a b c hab hbc => ?_, fun a b => ?_, fun a b c hab hbc => ?_, fun a b => ?_⟩
  · simp only [SortOrder.le, decide_eq_true_eq] at hab hbc ⊢
    exact Std.le_trans hab hbc
  · simp only [SortOrder.le, Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total
  · simp only [SortOrder.ge, decide_eq_true_eq] at hab hbc ⊢
    exact Std.le_trans hbc hab
  · simp only [SortOrder.ge, Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total

end LawfulSortOrder

instance : LawfulSortOrder Nat := LawfulSortOrder.ofLE Nat
instance : LawfulSortOrder Int := LawfulSortOrder.ofLE Int
instance : LawfulSortOrder Int8 := LawfulSortOrder.ofLE Int8
instance : LawfulSortOrder Int16 := LawfulSortOrder.ofLE Int16
instance : LawfulSortOrder Int32 := LawfulSortOrder.ofLE Int32
instance : LawfulSortOrder Int64 := LawfulSortOrder.ofLE Int64
instance : LawfulSortOrder UInt8 := LawfulSortOrder.ofLE UInt8
instance : LawfulSortOrder UInt16 := LawfulSortOrder.ofLE UInt16
instance : LawfulSortOrder UInt32 := LawfulSortOrder.ofLE UInt32
instance : LawfulSortOrder UInt64 := LawfulSortOrder.ofLE UInt64

instance : LawfulSortOrder Bool where
  le_trans := by decide
  le_total := by decide
  ge_trans := by decide
  ge_total := by decide

namespace LawfulSortOrder

/-- NumPy's sort orders on floats (`SortOrder.ofFloat`: NaNs last) are total preorders when `≤` is
transitive, and total on the numbers that are not NaN. -/
theorem ofFloat (α : Type u) [LE α] [DecidableLE α] (isNaN : α → Bool)
    (le_trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z)
    (le_total : ∀ {x y : α}, isNaN x = false → isNaN y = false → x ≤ y ∨ y ≤ x) :
    @LawfulSortOrder α (SortOrder.ofFloat α isNaN) := by
  letI := SortOrder.ofFloat α isNaN
  refine ⟨fun a b c hab hbc => ?_, fun a b => ?_, fun a b c hab hbc => ?_, fun a b => ?_⟩
  · simp only [SortOrder.le] at hab hbc ⊢
    cases ha : isNaN a <;> cases hb : isNaN b <;> cases hc : isNaN c <;>
      simp_all only [↓reduceIte, Bool.false_or, decide_eq_true_eq, Bool.true_or, Bool.false_eq_true]
    exact le_trans hab hbc
  · simp only [SortOrder.le]
    cases ha : isNaN a <;> cases hb : isNaN b <;> simp
    exact le_total ha hb
  · simp only [SortOrder.ge] at hab hbc ⊢
    cases ha : isNaN a <;> cases hb : isNaN b <;> cases hc : isNaN c <;>
      simp_all only [↓reduceIte, Bool.false_or, decide_eq_true_eq, Bool.true_or, Bool.false_eq_true]
    exact le_trans hbc hab
  · simp only [SortOrder.ge]
    cases ha : isNaN a <;> cases hb : isNaN b <;> simp
    exact (le_total ha hb).symm

end LawfulSortOrder

/-- The comparisons of `Float` are transitive, and total on the numbers that are not NaN
(`Numeric.Float.le_trans`, `Numeric.Float.le_total`), so NumPy's sort orders, NaNs last, are total
preorders. -/
instance : LawfulSortOrder Float := LawfulSortOrder.ofFloat Float Float.isNaN Float.le_trans
  Float.le_total

/-- The comparisons of `Float32` are transitive, and total on the numbers that are not NaN, so
NumPy's sort orders, NaNs last, are total preorders. -/
instance : LawfulSortOrder Float32 := LawfulSortOrder.ofFloat Float32 Float32.isNaN Float32.le_trans
  Float32.le_total

/-! ### Sorting lists -/

/-- The positions of the entries of `l`, in the order in which a stable sort by `le` puts them. -/
@[expose] def argsortList {α : Type u} (le : α → α → Bool) (l : List α) : List Nat :=
  (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.2)

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

@[simp] theorem length_argsortList : (argsortList le l).length = l.length := by
  simp [argsortList]

end Lists

/-! ### Sorting buffers

`List.mergeSort`, run on the positions `lo, …, lo + n - 1` of a buffer (`Storage.sortSeg`): the same
splits (the first half has `(n + 1) / 2` entries) and the same merges, so that the result is that of
`List.mergeSort` for every comparison, transitive or not. The merges run in place: the first half is
copied to scratch positions of the same buffer, then merged with the second half into the segment.
-/

namespace Storage

variable {α : Type u} [Storage α]

/-- The entry at position `i`, or `d` if there is none. -/
@[inline] def getD (b : Buf α) (i : Nat) (d : α) : α :=
  if h : i < size b then get b i h else d

/-- Appends `k` copies of `x`. -/
@[inline] def pushN (b : Buf α) (x : α) (k : Nat) : Buf α :=
  ufold k (fun _ _ b => push b x) b

theorem size_pushN (b : Buf α) (x : α) (k : Nat) : size (pushN b x k) = size b + k := by
  rw [pushN, ufold_eq_fold]
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.fold_succ, size_eq, toArray_push, Array.size_push] at ih ⊢; lia

theorem size_ofFn2' {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α) : size (ofFn2 outer inner row f) = outer * inner := by
  simp [size_eq]

/-- The first `n` entries of `b`. -/
@[inline] def prefixBuf (b : Buf α) (n : Nat) (h : n ≤ size b) : Buf α :=
  ofFn n fun i => get b i (Nat.lt_of_lt_of_le i.2 h)

/-- Copies the entries at positions `src, …, stop - 1` to the positions from `dst` on, in place when
the buffer is not shared. -/
@[specialize] def copyLoop {sz : Nat} (src dst stop : Nat) (hstop : stop ≤ sz)
    (hd : dst + (stop - src) ≤ sz) (b : Buf α) (hb : size b = sz) : {c : Buf α // size c = sz} :=
  if h : src < stop then
    copyLoop (src + 1) (dst + 1) stop hstop (by lia) (set b dst (get b src (by lia)) (by lia))
      (by rw [size_set, hb])
  else ⟨b, hb⟩
termination_by stop - src

/-- The merge of `List.merge`, in place in a buffer of size `sz`: merges the entries at positions
`pl, …, el - 1` (the first run, in scratch space) and `pr, …, er - 1` (the second run) into the
positions from `po` on, taking the entry of the first run when `le` holds. The output never
overtakes the second run: `po + (el - pl) = pr`. -/
@[specialize] def mergeGo (le : α → α → Bool) (sz el er : Nat) (hel : el ≤ sz) (her : er ≤ sz)
    (pl pr po : Nat) (hpo : po + (el - pl) = pr) (hpl : pl ≤ el) (hpr : pr ≤ er) (b : Buf α)
    (hb : size b = sz) : {c : Buf α // size c = sz} :=
  if h1 : pl < el then
    if h2 : pr < er then
      let x := get b pl (by lia)
      let y := get b pr (by lia)
      if le x y then
        mergeGo le sz el er hel her (pl + 1) pr (po + 1) (by lia) (by lia) hpr
          (set b po x (by lia)) (by rw [size_set, hb])
      else
        mergeGo le sz el er hel her pl (pr + 1) (po + 1) (by lia) hpl (by lia)
          (set b po y (by lia)) (by rw [size_set, hb])
    else copyLoop pl po el hel (by lia) b hb
  else ⟨b, hb⟩
termination_by (el - pl) + (er - pr)

/-- `List.mergeSort` on the positions `lo, …, lo + n - 1`, for `n ≤ 3`, without scratch space. -/
@[inline] def sortSmall (le : α → α → Bool) (sz lo n : Nat) (hlo : lo + n ≤ sz)
    (b : Buf α) (hb : size b = sz) : {c : Buf α // size c = sz} :=
  if h3 : n = 3 then
    let x := get b lo (by lia)
    let y := get b (lo + 1) (by lia)
    let z := get b (lo + 2) (by lia)
    let w (x y z : α) : {c : Buf α // size c = sz} :=
      ⟨set (set (set b lo x (by lia)) (lo + 1) y (by simp only [size_set]; lia)) (lo + 2) z
        (by simp only [size_set]; lia), by simp only [size_set, hb]⟩
    if le x y then
      if le x z then (if le y z then ⟨b, hb⟩ else w x z y) else w z x y
    else
      if le y z then (if le x z then w y x z else w y z x) else w z y x
  else if h2 : n = 2 then
    let x := get b lo (by lia)
    let y := get b (lo + 1) (by lia)
    if le x y then ⟨b, hb⟩
    else ⟨set (set b lo y (by lia)) (lo + 1) x (by simp only [size_set]; lia),
      by simp only [size_set, hb]⟩
  else ⟨b, hb⟩

/-- The first position `p` from `i` on, below `e`, such that `le b[p] y` fails, or `e` if there
is none. In a merge whose second run starts with `y`, the entries of the first run before `p`
come first, in place. -/
@[specialize] def scanLe (le : α → α → Bool) (b : Buf α) (y : α) (e : Nat) (he : e ≤ size b)
    (i : Nat) : Nat :=
  if h : i < e then
    if le (get b i (by lia)) y then scanLe le b y e he (i + 1) else i
  else i
termination_by e - i

theorem scanLe_bounds (le : α → α → Bool) (b : Buf α) (y : α) (e : Nat) (he : e ≤ size b)
    (i : Nat) (hi : i ≤ e) : i ≤ scanLe le b y e he i ∧ scanLe le b y e he i ≤ e := by
  fun_induction scanLe le b y e he i with
  | case1 i h hle ih => have := ih (by lia); lia
  | case2 i h hle => lia
  | case3 i h => lia

theorem sortSeg_bounds2 {lo n s sz m p : Nat} (hmn : m < n) (hn : lo + n ≤ s) (hsn : s + m ≤ sz)
    (hp1 : lo ≤ p) (hp2 : p ≤ lo + m) :
    lo + m ≤ sz ∧ s + (lo + m - p) ≤ sz ∧ lo + n ≤ sz ∧ p + (s + (lo + m - p) - s) = lo + m ∧
      s ≤ s + (lo + m - p) ∧ lo + m ≤ lo + n ∧ lo + m < sz ∧ lo ≤ lo + m := by
  lia

theorem sortSeg_halves {n : Nat} (h4 : 4 ≤ n) :
    2 ≤ (n + 1) / 2 ∧ 2 ≤ n - (n + 1) / 2 ∧ (n + 1) / 2 < n ∧ n - (n + 1) / 2 < n ∧
      ((n + 1) / 2 + 1) / 2 ≤ (n + 1) / 2 ∧ (n - (n + 1) / 2 + 1) / 2 ≤ (n + 1) / 2 := by
  lia

theorem sortSeg_bounds {lo n s sz m : Nat} (hmn : m ≤ n) (hn : lo + n ≤ s) (hsn : s + m ≤ sz) :
    lo + m ≤ s ∧ lo + m + (n - m) ≤ s ∧ s + m ≤ sz ∧ lo + n ≤ sz ∧ lo + (s + m - s) = lo + m ∧
      s ≤ s + m ∧ lo + m ≤ lo + n ∧ s + (lo + m - lo) ≤ sz ∧ lo + m ≤ sz := by
  lia

/-- The merge of the halves `lo, …, lo + m - 1` and `lo + m, …, lo + n - 1` (`m = (n + 1) / 2`) of a
segment, when the entries of the first half before position `p` come first: they stay in place, the
rest of the first half is copied to the scratch positions from `s` on, and merged with the second
half into the positions from `p` on. -/
@[inline] def mergeFrom (le : α → α → Bool) (s sz lo n p : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (hp1 : lo ≤ p) (hp2 : p ≤ lo + (n + 1) / 2) (c : Buf α)
    (hc : size c = sz) : {c : Buf α // size c = sz} :=
  have hb2 := sortSeg_bounds2 (sortSeg_halves h4).2.2.1 hn hsn hp1 hp2
  let c3 := copyLoop p s (lo + (n + 1) / 2) hb2.1 hb2.2.1 c hc
  mergeGo le sz (s + (lo + (n + 1) / 2 - p)) (lo + n) hb2.2.1 hb2.2.2.1 s (lo + (n + 1) / 2) p
    hb2.2.2.2.1 hb2.2.2.2.2.1 hb2.2.2.2.2.2.1 c3.1 c3.2

/-- The merge of the two sorted halves of a segment (see `mergeFrom`): the entries of the first half
that come before the first entry `y` of the second half (`scanLe`) stay in place. -/
@[inline] def mergeHalves (le : α → α → Bool) (s sz lo n : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (c : Buf α) (hc : size c = sz) : {c : Buf α // size c = sz} :=
  have hb0 := sortSeg_bounds2 (sortSeg_halves h4).2.2.1 hn hsn (Nat.le_refl lo)
    (Nat.le_add_right lo ((n + 1) / 2))
  let y := get c (lo + (n + 1) / 2) (by rw [hc]; exact hb0.2.2.2.2.2.2.1)
  have hp := scanLe_bounds le c y (lo + (n + 1) / 2) (by rw [hc]; exact hb0.1) lo
    hb0.2.2.2.2.2.2.2
  mergeFrom le s sz lo n (scanLe le c y (lo + (n + 1) / 2) (by rw [hc]; exact hb0.1) lo) h4 hn hsn
    hp.1 hp.2 c hc

/-- `List.mergeSort` on the positions `lo, …, lo + n - 1` of a buffer of size `sz`, for `n ≥ 4`,
with the scratch positions `s, …, s + (n + 1) / 2 - 1` after the segment. -/
@[specialize] def sortSeg (le : α → α → Bool) (s sz lo n : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) : {c : Buf α // size c = sz} :=
  let m := (n + 1) / 2
  have hm := sortSeg_halves h4
  have hb' := sortSeg_bounds (Nat.le_of_lt hm.2.2.1) hn hsn
  let c1 : {c : Buf α // size c = sz} :=
    if h : 4 ≤ m then
      sortSeg le s sz lo m h hb'.1 (Nat.le_trans (Nat.add_le_add_left hm.2.2.2.2.1 _) hsn) b hb
    else sortSmall le sz lo m hb'.2.2.2.2.2.2.2.2 b hb
  let c2 : {c : Buf α // size c = sz} :=
    if h : 4 ≤ n - m then
      sortSeg le s sz (lo + m) (n - m) h hb'.2.1
        (Nat.le_trans (Nat.add_le_add_left hm.2.2.2.2.2 _) hsn) c1.1 c1.2
    else sortSmall le sz (lo + m) (n - m) (by lia) c1.1 c1.2
  mergeHalves le s sz lo n h4 hn hsn c2.1 c2.2
termination_by n
decreasing_by
  · exact hm.2.2.1
  · exact hm.2.2.2.1

/-- `List.mergeSort` on the positions `lo, …, lo + n - 1` of a buffer of size `sz`, with the scratch
positions `s, …, s + (n + 1) / 2 - 1` after the segment. -/
@[inline] def sortSeg' (le : α → α → Bool) (s sz lo n : Nat) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) : {c : Buf α // size c = sz} :=
  if h : 4 ≤ n then sortSeg le s sz lo n h hn hsn b hb
  else sortSmall le sz lo n (by lia) b hb

/-- Sorts the segments of positions `p * L, …, p * L + L - 1` of a buffer of size `sz`, for
`p < cnt`, segment `p` for the comparison `le (p * L)`, with the scratch positions from `s` on. -/
@[inline] def sortSegs (le : Nat → α → α → Bool) (s sz cnt L : Nat) (hs : cnt * L ≤ s)
    (hsz : s + (L + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) : {c : Buf α // size c = sz} :=
  ufold cnt (fun p hp c => sortSeg' (le (p * L)) s sz (p * L) L
    (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L hp) hs) hsz c.1 c.2) ⟨b, hb⟩

/-- The position of entry `k` of lane `(q, r)` of a buffer of `outer * L * inner` entries:
`(q * L + k) * inner + r`. Lane `(q, r)` is the `p`-th lane, for `p = q * inner + r`. -/
@[expose] def lanePos (L inner q r k : Nat) : Nat := (q * L + k) * inner + r

theorem lanePos_lt {outer L inner q r k : Nat} (hq : q < outer) (hr : r < inner) (hk : k < L) :
    lanePos L inner q r k < outer * L * inner := by
  unfold lanePos
  have h1 : q * L + k < outer * L := by
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at this; lia
  have h2 : (q * L + k) * inner + r < (q * L + k + 1) * inner := by rw [Nat.succ_mul]; lia
  have h3 : (q * L + k + 1) * inner ≤ outer * L * inner := Nat.mul_le_mul_right _ h1
  lia

theorem lanePos_div_mod {outer L inner p k : Nat} (hp : p < outer * inner) (hk : k < L) :
    (p / inner) * (L * inner) + p % inner + k * inner = lanePos L inner (p / inner) (p % inner) k ∧
      lanePos L inner (p / inner) (p % inner) k < outer * L * inner := by
  have hpos : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  refine ⟨?_, lanePos_lt (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp))
    (Nat.mod_lt _ hpos) hk⟩
  unfold lanePos
  rw [Nat.add_mul, Nat.mul_assoc]
  lia

/-- The lanes of a buffer of `outer * L * inner` entries, one after the other: entry `p * L + k` is
entry `k` of lane `p`. -/
@[inline] def gatherLanes (outer L inner : Nat) (b : Buf α) (hb : size b = outer * L * inner) :
    Buf α :=
  ofFn2 (outer * inner) L
    (fun p hp => (⟨(p / inner) * (L * inner) + p % inner, fun k hk => by
      rw [(lanePos_div_mod hp hk).1, hb]; exact (lanePos_div_mod hp hk).2⟩ :
        {base : Nat // ∀ k, k < L → base + k * inner < size b}))
    (fun base k hk => get b (base.1 + k * inner) (base.2 k hk))

/-- The inverse of `gatherLanes`: from a buffer holding the `outer * inner` lanes of length `L` one
after the other, the buffer of `outer * L * inner` entries whose entry `k` of lane `(q, r)`, at
`lanePos L inner q r k`, is entry `k` of lane `q * inner + r`. -/
@[inline] def scatterLanes (outer L inner : Nat) (w : Buf α) (hw : outer * inner * L ≤ size w) :
    Buf α :=
  ofFn2 (outer * L) inner
    (fun t ht => (⟨(t / L) * (inner * L) + t % L, fun r hr =>
      Nat.lt_of_lt_of_le (by rw [(lanePos_div_mod ht hr).1]; exact (lanePos_div_mod ht hr).2) hw⟩ :
        {base : Nat // ∀ r, r < inner → base + r * L < size w}))
    (fun base r hr => get w (base.1 + r * L) (base.2 r hr))

theorem sortLanes_bounds {outer L inner N : Nat} (hN : N = outer * L * inner) :
    outer * inner * L ≤ N ∧ N + (L + 1) / 2 ≤ N + (L + 1) / 2 ∧
      outer * inner * L ≤ N + (L + 1) / 2 := by
  subst hN
  have : outer * inner * L = outer * L * inner := Nat.mul_right_comm _ _ _
  lia

/-- Sorts every lane of a buffer of `outer * L * inner` entries (lane `(q, r)` is made of the
entries at `lanePos L inner q r k` for `k < L`) with `List.mergeSort` for the comparison `le`.
The lanes are gathered one after the other in a work buffer, with scratch space after them (when
`inner = 1` the lanes are already one after the other), sorted there, and scattered back. -/
@[specialize] def sortLanes (le : α → α → Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : Buf α :=
  if h0 : size b = 0 then b
  else
    let x0 := get b 0 (by lia)
    have hB := sortLanes_bounds hb
    let w : {w : Buf α // size w = size b + (L + 1) / 2} :=
      if inner = 1 then ⟨pushN b x0 ((L + 1) / 2), size_pushN ..⟩
      else ⟨pushN (gatherLanes outer L inner b hb) x0 ((L + 1) / 2), by
        rw [size_pushN, gatherLanes, size_ofFn2', hb, Nat.mul_right_comm]⟩
    let w := sortSegs (fun _ => le) (size b) (size b + (L + 1) / 2) (outer * inner) L hB.1
      (Nat.le_refl _) w.1 w.2
    if inner = 1 then prefixBuf w.1 (size b) (by rw [w.2]; lia)
    else scatterLanes outer L inner w.1 (by rw [w.2]; exact hB.2.2)

/-- The positions of the entries of every lane of a buffer of `outer * L * inner` entries (see
`sortLanes`), in the order of `List.mergeSort` for the comparison `le`: `argsortList`. The positions
`0, …, L - 1` of every lane are sorted, comparing the entries at these positions. -/
@[specialize] def argsortLanes (le : α → α → Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : Buf Nat :=
  if h0 : size b = 0 then empty 0
  else
    let x0 := get b 0 (by lia)
    have hB := sortLanes_bounds hb
    let v : Buf α := if inner = 1 then b else gatherLanes outer L inner b hb
    let w : Buf Nat :=
      pushN (ofFn2 (outer * inner) L (fun _ _ => ()) (fun _ k _ => k)) 0 ((L + 1) / 2)
    let w := sortSegs (fun o i j => le (getD v (o + i) x0) (getD v (o + j) x0))
      (size b) (size b + (L + 1) / 2) (outer * inner) L hB.1 (Nat.le_refl _) w
      (by rw [size_pushN, size_ofFn2', hb, Nat.mul_right_comm])
    if inner = 1 then prefixBuf w.1 (size b) (by rw [w.2]; lia)
    else scatterLanes outer L inner w.1 (by rw [w.2]; exact hB.2.2)

theorem size_scatterLanes (outer L inner : Nat) (w : Buf α) (hw : outer * inner * L ≤ size w) :
    size (scatterLanes outer L inner w hw) = outer * L * inner := by
  simp [scatterLanes, size_ofFn2']

theorem size_sortLanes (le : α → α → Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : size (sortLanes le outer L inner b hb) = size b := by
  unfold sortLanes
  split
  · rfl
  · dsimp only
    split
    · exact size_ofFn _ _
    · rw [size_scatterLanes, hb]

theorem size_argsortLanes (le : α → α → Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : size (argsortLanes le outer L inner b hb) = size b := by
  unfold argsortLanes
  split
  · rename_i h; simp [size_eq, ← h]
  · dsimp only
    split
    · exact size_ofFn _ _
    · rw [size_scatterLanes, hb]

end Storage

/-- The size of a shape, split at an axis: the axes before it, the axis, and the axes after it. -/
theorem size_eq_lanes {s : Shape} {axis : Nat} (hax : axis < s.length) :
    s.size = size (s.take axis) * s.getD axis 0 * size (s.drop (axis + 1)) := by
  conv => lhs; rw [← List.take_append_drop axis s]
  rw [List.drop_eq_getElem_cons hax, size_append, size_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hax, Option.getD_some, Nat.mul_assoc]
/-! ### Lanes -/

theorem filterMap_range_eq_ofFn {β : Type v} {n : Nat} (f : Nat → Option β) (g : Fin n → β)
    (h : ∀ k : Fin n, f k = some (g k)) : (List.range n).filterMap f = List.ofFn g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.ofFn_succ_last,
      ih (fun k => g k.castSucc) (fun k => h k.castSucc)]
    have := h (Fin.last n)
    simp only [Fin.val_last] at this
    simp [this]

theorem getD_lt_of_inBounds {s : Shape} {axis : Nat} (hax : axis < s.length) {j : List Nat}
    (hj : InBounds j s) : j.getD axis 0 < s.getD axis 0 := by
  have : s.getD axis 0 = s[axis] := by simp [List.getD_eq_getElem?_getD, hax]
  rw [this]
  exact hj.getD_lt hax

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The lane of `a` along `axis` through `i`, a multi-index of the other axes: the list of the
entries of `a` at `i` with `k` inserted at position `axis`, for `k` below the length of `axis`
(`lane_eq_ofFn`). -/
@[expose] def lane (a : NDArray α) (axis : Nat) (i : List Nat) : List α :=
  (List.range (a.shape.getD axis 0)).filterMap fun k => a[i.insertIdx axis k]?

theorem lane_eq_ofFn (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) :
    a.lane axis i =
      List.ofFn fun k : Fin (a.shape.getD axis 0) => a[i.insertIdx axis k]'(select_inBounds k.2 hi) :=
  filterMap_range_eq_ofFn _ _ fun _ => getElem?_pos a _ _

theorem length_lane (a : NDArray α) (axis : Nat) {i : List Nat}
    (hi : InBounds i (a.shape.eraseIdx axis)) : (a.lane axis i).length = a.shape.getD axis 0 := by
  simp [lane_eq_ofFn a axis hi]

theorem getD_lt_length_lane (a : NDArray α) {axis : Nat} (hax : axis < a.ndim) {j : List Nat}
    (hj : InBounds j a.shape) : j.getD axis 0 < (a.lane axis (j.eraseIdx axis)).length := by
  rw [length_lane a axis (hj.eraseIdx axis)]
  exact getD_lt_of_inBounds hax hj

/-- Applies `f`, which must preserve lengths, to every lane of `a` along `axis` (`lane_mapLanes`).
Each lane is computed once. -/
def mapLanes (f : List α → List β) (hf : ∀ l, (f l).length = l.length) (a : NDArray α) (axis : Nat)
    (hax : axis < a.ndim) : NDArray β :=
  let outer : Shape := a.shape.eraseIdx axis
  let lanes : Array (Array β) := Array.ofFn fun p : Fin outer.size =>
    (f (a.lane axis (unflattenIndex outer p))).toArray
  ofFn a.shape fun j hj =>
    have hp : flatIndex outer (j.eraseIdx axis) < lanes.size := by
      simpa [lanes] using flatIndex_lt (hj.eraseIdx axis)
    (lanes[flatIndex outer (j.eraseIdx axis)]'hp)[j.getD axis 0]'(by
      simp only [lanes, Array.getElem_ofFn, List.size_toArray, hf, outer,
        unflattenIndex_flatIndex (hj.eraseIdx axis)]
      exact getD_lt_length_lane a hax hj)

/-! ### Sorting arrays -/

/-- Sorts every lane of `a` along `axis` with the stable merge sort for the comparison `le`
(`List.mergeSort`, run on buffers by `Storage.sortLanes`). -/
@[specialize]
def sortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray α :=
  have h := size_eq_lanes (s := a.shape) hax
  ⟨a.shape, Storage.sortLanes le (Shape.size (a.shape.take axis)) (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) a.buf (by rw [a.size_buf, h]),
    by rw [Storage.size_sortLanes, a.size_buf]⟩

/-- The positions of the entries of every lane of `a` along `axis`, in the order in which a stable
sort by `le` puts them (`argsortList`, run on buffers by `Storage.argsortLanes`). -/
@[specialize]
def argsortBy (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) : NDArray Nat :=
  have h := size_eq_lanes (s := a.shape) hax
  ⟨a.shape, Storage.argsortLanes le (Shape.size (a.shape.take axis)) (a.shape.getD axis 0)
      (Shape.size (a.shape.drop (axis + 1))) a.buf (by rw [a.size_buf, h]),
    by rw [Storage.size_argsortLanes, a.size_buf]⟩

variable (le : α → α → Bool) (a : NDArray α) (axis : Nat) (hax : axis < a.ndim)

variable {i : List Nat}

end NDArray

/-! ### The array API's `sort` and `argsort` -/

namespace NDArray

variable {α : Type u} [Storage α] [SortOrder α]

/-- Sorts every lane of `a` along `axis`, in NumPy's ascending order, or descending order if
`descending`. The sort is stable: entries that compare as equal keep their order, also in
descending sorts, as in NumPy. For floats, NaNs come last in both orders. -/
@[specialize]
def sort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool := false) :
    NDArray α :=
  if descending then a.sortBy SortOrder.ge axis hax else a.sortBy SortOrder.le axis hax

/-- The positions of the entries of every lane of `a` along `axis` in the order of `sort`, as NumPy's
`argsort` (whose result has the data type `int64`). -/
@[specialize]
def argsort (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) (descending : Bool := false) :
    NDArray Nat :=
  if descending then a.argsortBy SortOrder.ge axis hax else a.argsortBy SortOrder.le axis hax

/-- `sort` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`. Returns `none` for an axis out of range, in particular for 0-dimensional arrays. The sort is
always stable, which the array API allows when `stable` is `false`. -/
@[specialize]
def sort? (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false)
    (_stable : Bool := true) : Option (NDArray α) :=
  match axis with
  | none => some (a.flatten.sort 0 (by simp [flatten, ndim]) descending)
  | some ax =>
    match h : normalizeAxis a.ndim ax with
    | none => none
    | some k => some (a.sort k (normalizeAxis_lt h) descending)

/-- `argsort` as in NumPy: along `axis`, possibly negative, or of the flattened array if `axis` is
`none`. Returns `none` for an axis out of range. As NumPy, a 0-dimensional array is treated as a
1-dimensional array with one entry. -/
@[specialize]
def argsort? (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false)
    (_stable : Bool := true) : Option (NDArray Nat) :=
  match axis with
  | none => some (a.flatten.argsort 0 (by simp [flatten, ndim]) descending)
  | some ax =>
    if a.ndim = 0 then
      match normalizeAxis 1 ax with
      | none => none
      | some _ => some (a.flatten.argsort 0 (by simp [flatten, ndim]) descending)
    else
      match h : normalizeAxis a.ndim ax with
      | none => none
      | some k => some (a.argsort k (normalizeAxis_lt h) descending)

/-- `sort` as in NumPy. Panics for an axis out of range. -/
@[specialize]
def sort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) : NDArray α :=
  getOrPanic (a.sort? axis descending) "sort: axis out of range"

/-- `argsort` as in NumPy. Panics for an axis out of range. -/
@[specialize]
def argsort! (a : NDArray α) (axis : Option Int := some (-1)) (descending : Bool := false) :
    NDArray Nat :=
  getOrPanic (a.argsort? axis descending) "argsort: axis out of range"

end NDArray

end Numeric
