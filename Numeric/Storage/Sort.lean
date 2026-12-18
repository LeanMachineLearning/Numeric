/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.Storage
public import Numeric.Properties.Storage

/-!
# Sorting buffers

The kernels of `NDArray.sortBy`, `NDArray.argsortBy`, `NDArray.sort` and `NDArray.argsort`:
`Storage.sortLanes` sorts every lane of a buffer with the merge sort of `List.mergeSort` (the same
splits and merges, in place), and `Storage.argsortLanes` sorts the entries of every lane together
with their positions in the same way (`argsortList`), on a buffer of pairs (`Storage.PairBuf`, with
the kernels `sortSegsP` written for it). With `lawful`, for a comparison that is a total preorder
(`IsTotalPreorder`), whose stable sort is determined, they skip the merges of runs already in order,
leave a lane in order as it is (`chainLe`) and reverse a lane whose entries strictly decrease
(`chainGt`, `reverseLoop`). Their properties are in `Numeric.Properties.Storage.Sort`.
-/

public section

universe u v

namespace Numeric

/-! ### Sorting lists -/

/-- The positions of the entries of `l`, in the order in which a stable sort by `le` puts them. -/
@[expose] def argsortList {α : Type u} (le : α → α → Bool) (l : List α) : List Nat :=
  (l.zipIdx.mergeSort fun p q => le p.1 q.1).map (·.2)

section Lists

variable {α : Type u} (le : α → α → Bool) (l : List α)

@[simp] theorem length_argsortList : (argsortList le l).length = l.length := by
  simp [argsortList]

/-- `argsortList le l`, written with `List.mergeSortFuel`, which the kernel evaluates
(`argsortListFuel_eq`): the form of `argsortList` in specifications. -/
@[expose] def argsortListFuel : List Nat :=
  (l.zipIdx.mergeSortFuel (fun p q => le p.1 q.1) l.length).map (·.2)

theorem argsortListFuel_eq : argsortListFuel le l = argsortList le l := by
  rw [argsortListFuel, argsortList, List.mergeSortFuel_eq_mergeSort _ _ _ (by simp)]

end Lists

/-! ### Buffers of pairs -/

namespace Storage

/-- Two buffers of the same size, read as one buffer of pairs (`Storage.pair`). -/
structure PairBuf (α : Type u) (β : Type v) [Storage α] [Storage β] where
  /-- The first components. -/
  fst : Buf α
  /-- The second components. -/
  snd : Buf β
  size_eq : size fst = size snd

theorem zip_push_push {α : Type u} {β : Type v} {as : Array α} {bs : Array β} (h : as.size = bs.size)
    (x : α) (y : β) : (as.push x).zip (bs.push y) = (as.zip bs).push (x, y) := by
  apply Array.toList_inj.1
  simp only [Array.toList_zip, Array.toList_push]
  rw [List.zip_append (by simp [h])]
  rfl

theorem zip_set_set {α : Type u} {β : Type v} {as : Array α} {bs : Array β} (h : as.size = bs.size)
    (i : Nat) (x : α) (y : β) (hi : i < as.size) :
    (as.set i x hi).zip (bs.set i y (h ▸ hi)) = (as.zip bs).set i (x, y) (by simp [Array.size_zip]; lia) := by
  apply Array.ext (by simp [Array.size_zip])
  intro j h1 h2
  rw [Array.getElem_zip, Array.getElem_set, Array.getElem_set, Array.getElem_set]
  by_cases hj : i = j
  · simp [hj]
  · simp [hj, Array.getElem_zip]

/-- The entry at position `i` of a buffer of pairs. Inlined, so that the merges of
`argsortLanes` build no pair. -/
@[inline] def PairBuf.get {α : Type u} {β : Type v} [Storage α] [Storage β] (b : PairBuf α β) (i : Nat)
    (h : i < size b.fst) : α × β :=
  (Storage.get b.fst i h, Storage.get b.snd i (b.size_eq ▸ h))

/-- Replaces the entry at position `i` of a buffer of pairs, in place when it is not shared. -/
@[inline] def PairBuf.set {α : Type u} {β : Type v} [Storage α] [Storage β] (b : PairBuf α β) (i : Nat)
    (x : α × β) (h : i < size b.fst) : PairBuf α β :=
  ⟨Storage.set b.fst i x.1 h, Storage.set b.snd i x.2 (b.size_eq ▸ h), by
    rw [size_set, size_set, b.size_eq]⟩

/-- Appends an entry to a buffer of pairs. -/
@[inline] def PairBuf.push {α : Type u} {β : Type v} [Storage α] [Storage β] (b : PairBuf α β)
    (x : α × β) : PairBuf α β :=
  ⟨Storage.push b.fst x.1, Storage.push b.snd x.2, by
    rw [Storage.size_eq, Storage.size_eq, toArray_push, toArray_push, Array.size_push,
      Array.size_push, ← Storage.size_eq, ← Storage.size_eq, b.size_eq]⟩

/-- The storage of pairs in two buffers, one per component: the merges of `argsortLanes` move the
entries of a lane together with their positions, without building pairs. -/
@[expose, reducible, inline] def pair (α : Type u) (β : Type v) [Storage α] [Storage β] :
    Storage (α × β) where
  Buf := PairBuf α β
  toArray b := (toArray b.fst).zip (toArray b.snd)
  ext {b c} h := by
    obtain ⟨b1, b2, hb⟩ := b
    obtain ⟨c1, c2, hc⟩ := c
    have hb' : (toArray b1).size = (toArray b2).size := by rw [← size_eq, ← size_eq, hb]
    have hc' : (toArray c1).size = (toArray c2).size := by rw [← size_eq, ← size_eq, hc]
    have h1 := congrArg (fun z => z.map Prod.fst) h
    have h2 := congrArg (fun z => z.map Prod.snd) h
    simp only [Array.map_fst_zip (Nat.le_of_eq hb'), Array.map_fst_zip (Nat.le_of_eq hc'),
      Array.map_snd_zip (Nat.le_of_eq hb'.symm), Array.map_snd_zip (Nat.le_of_eq hc'.symm)] at h1 h2
    have e1 := Storage.ext h1
    have e2 := Storage.ext h2
    subst e1 e2
    rfl
  size b := size b.fst
  size_eq b := by
    rw [Array.size_zip, ← size_eq, ← size_eq, b.size_eq, Nat.min_self]
  get := PairBuf.get
  get_eq b i h := by
    rw [PairBuf.get, Array.getElem_zip, get_eq, get_eq]
  empty c := ⟨empty c, empty c, by rw [size_eq, size_eq, toArray_empty, toArray_empty]; rfl⟩
  toArray_empty c := by simp
  push := PairBuf.push
  toArray_push b x := by
    simp only [PairBuf.push, toArray_push]
    exact zip_push_push (by rw [← size_eq, ← size_eq, b.size_eq]) x.1 x.2
  set := PairBuf.set
  toArray_set b i x h := by
    simp only [PairBuf.set, toArray_set]
    exact zip_set_set (by rw [← size_eq, ← size_eq, b.size_eq]) i x.1 x.2 _

end Storage

/-! ### Sorting buffers

`List.mergeSort`, run on the positions `lo, …, lo + n - 1` of a buffer (`Storage.sortSeg`): the same
splits (the first half has `(n + 1) / 2` entries) and the same merges, so that the result is that of
`List.mergeSort` for every comparison, transitive or not. The merges run in place: the first half is
copied to scratch positions of the same buffer, then merged with the second half into the segment.
-/

namespace Storage

variable {α : Type u} [Storage α]

/-- `le` is a total preorder: transitive, and total in the sense of `List.pairwise_mergeSort`. The
merge sorts may then skip the merges of runs already in order. -/
@[expose] def IsTotalPreorder (le : α → α → Bool) : Prop :=
  (∀ a b c, le a b = true → le b c = true → le a c = true) ∧ ∀ a b, (le a b || le b a) = true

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

/-- The merge of the halves `lo, …, lo + m - 1` and `lo + m, …, lo + n - 1` (`m = (n + 1) / 2`) of a
segment, when the entries of the first half before position `p` come first: they stay in place, the
rest of the first half is copied to the scratch positions from `s` on, and merged with the second
half into the positions from `p` on. -/
@[inline] def mergeFrom (le : α → α → Bool) (s sz lo n p : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (hp1 : lo ≤ p) (hp2 : p ≤ lo + (n + 1) / 2) (c : Buf α)
    (hc : size c = sz) : {c : Buf α // size c = sz} :=
  let c3 := copyLoop p s (lo + (n + 1) / 2) (by lia) (by lia) c hc
  mergeGo le sz (s + (lo + (n + 1) / 2 - p)) (lo + n) (by lia) (by lia) s (lo + (n + 1) / 2) p
    (by lia) (by lia) (by lia) c3.1 c3.2

/-- The merge of the two sorted halves of a segment (see `mergeFrom`): the entries of the first half
that come before the first entry `y` of the second half (`scanLe`) stay in place. When `lawful` (the
comparison is a total preorder, so that the halves are sorted), the merge is skipped if the last entry
of the first half comes before `y`: the halves are then in order. -/
@[inline] def mergeHalves (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (c : Buf α) (hc : size c = sz) :
    {c : Buf α // size c = sz} :=
  let y := get c (lo + (n + 1) / 2) (by rw [hc]; lia)
  if lawful && le (get c (lo + (n + 1) / 2 - 1) (by rw [hc]; lia)) y then ⟨c, hc⟩
  else
    have hp := scanLe_bounds le c y (lo + (n + 1) / 2) (by rw [hc]; lia) lo
      (Nat.le_add_right lo ((n + 1) / 2))
    mergeFrom le s sz lo n (scanLe le c y (lo + (n + 1) / 2) (by rw [hc]; lia) lo) h4 hn hsn
      hp.1 hp.2 c hc

/-- Whether the entries at positions `i, …, e - 1` are in order for `le`: `le` holds between
consecutive ones. -/
@[specialize] def chainLe (le : α → α → Bool) (b : Buf α) (e : Nat) (he : e ≤ size b) (i : Nat) :
    Bool :=
  if h : i + 1 < e then
    le (get b i (by lia)) (get b (i + 1) (by lia)) && chainLe le b e he (i + 1)
  else true
termination_by e - i

/-- Whether the entries at positions `i, …, e - 1` strictly decrease for `le`: `le` fails between
consecutive ones. -/
@[specialize] def chainGt (le : α → α → Bool) (b : Buf α) (e : Nat) (he : e ≤ size b) (i : Nat) :
    Bool :=
  if h : i + 1 < e then
    !le (get b i (by lia)) (get b (i + 1) (by lia)) && chainGt le b e he (i + 1)
  else true
termination_by e - i

/-- Reverses the entries at positions `i, …, j` in place. -/
@[specialize] def reverseLoop {sz : Nat} (i j : Nat) (hj : j < sz) (b : Buf α) (hb : size b = sz) :
    {c : Buf α // size c = sz} :=
  if h : i < j then
    let x := get b i (by lia)
    let y := get b j (by lia)
    reverseLoop (i + 1) (j - 1) (by lia) (set (set b i y (by lia)) j x (by simp only [size_set]; lia))
      (by simp only [size_set, hb])
  else ⟨b, hb⟩
termination_by j - i

/-- `List.mergeSort` on the positions `lo, …, lo + n - 1` of a buffer of size `sz`, for `n ≥ 4`,
with the scratch positions `s, …, s + (n + 1) / 2 - 1` after the segment. With `lawful`, for a total
preorder, merges of halves already in order are skipped (`mergeHalves`). -/
@[specialize] def sortSeg (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) :
    {c : Buf α // size c = sz} :=
  let m := (n + 1) / 2
  let c1 : {c : Buf α // size c = sz} :=
    if h : 4 ≤ m then
      sortSeg le lawful s sz lo m h (by lia) (by lia) b hb
    else sortSmall le sz lo m (by lia) b hb
  let c2 : {c : Buf α // size c = sz} :=
    if h : 4 ≤ n - m then
      sortSeg le lawful s sz (lo + m) (n - m) h (by lia) (by lia) c1.1 c1.2
    else sortSmall le sz (lo + m) (n - m) (by lia) c1.1 c1.2
  mergeHalves le lawful s sz lo n h4 hn hsn c2.1 c2.2
termination_by n
decreasing_by all_goals lia

/-- `List.mergeSort` on the positions `lo, …, lo + n - 1` of a buffer of size `sz`, with the scratch
positions `s, …, s + (n + 1) / 2 - 1` after the segment. With `lawful`, for a total preorder, a
segment already in order is left as it is, and one whose entries strictly decrease is reversed. -/
@[inline] def sortSeg' (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) : {c : Buf α // size c = sz} :=
  if lawful && chainLe le b (lo + n) (by rw [hb]; lia) lo then ⟨b, hb⟩
  else if h0 : 0 < n ∧ (lawful && chainGt le b (lo + n) (by rw [hb]; lia) lo) = true then
    reverseLoop lo (lo + n - 1) (by lia) b hb
  else if h : 4 ≤ n then sortSeg le lawful s sz lo n h hn hsn b hb
  else sortSmall le sz lo n (by lia) b hb

/-- Sorts the segments of positions `p * L, …, p * L + L - 1` of a buffer of size `sz`, for
`p < cnt`, segment `p` for the comparison `le (p * L)`, with the scratch positions from `s` on. -/
@[inline] def sortSegs (le : Nat → α → α → Bool) (lawful : Bool) (s sz cnt L : Nat)
    (hs : cnt * L ≤ s) (hsz : s + (L + 1) / 2 ≤ sz) (b : Buf α) (hb : size b = sz) :
    {c : Buf α // size c = sz} :=
  ufold cnt (fun p hp c => sortSeg' (le (p * L)) lawful s sz (p * L) L
    (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L hp) hs) hsz c.1 c.2) ⟨b, hb⟩

/-! ### Sorting buffers of pairs

The merge sort of `sortSegs` on a buffer of pairs (`PairBuf`), comparing the first components: the
same code as `sortSegs` on `Storage.pair` (`sortSegsP_eq`), written on the two buffers so that the
compiler builds no pair. `argsortLanes` sorts the entries of the lanes with their positions with it.
-/

section Pairs

variable {β : Type v} [Storage β]

theorem PairBuf.size_set (b : PairBuf α β) (i : Nat) (x : α × β) (h : i < size b.fst) :
    size (b.set i x h).fst = size b.fst := by
  simp only [PairBuf.set, Storage.size_set]

/-- `copyLoop` on a buffer of pairs. -/
@[specialize] def copyLoopP {sz : Nat} (src dst stop : Nat) (hstop : stop ≤ sz)
    (hd : dst + (stop - src) ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    {c : PairBuf α β // size c.fst = sz} :=
  if h : src < stop then
    copyLoopP (src + 1) (dst + 1) stop hstop (by lia) (b.set dst (b.get src (by lia)) (by lia))
      (by rw [PairBuf.size_set, hb])
  else ⟨b, hb⟩
termination_by stop - src

/-- `mergeGo` on a buffer of pairs, comparing the first components with `le`. -/
@[specialize] def mergeGoP (le : α → α → Bool) (sz el er : Nat) (hel : el ≤ sz) (her : er ≤ sz)
    (pl pr po : Nat) (hpo : po + (el - pl) = pr) (hpl : pl ≤ el) (hpr : pr ≤ er) (b : PairBuf α β)
    (hb : size b.fst = sz) : {c : PairBuf α β // size c.fst = sz} :=
  if h1 : pl < el then
    if h2 : pr < er then
      let x := b.get pl (by lia)
      let y := b.get pr (by lia)
      if le x.1 y.1 then
        mergeGoP le sz el er hel her (pl + 1) pr (po + 1) (by lia) (by lia) hpr
          (b.set po x (by lia)) (by rw [PairBuf.size_set, hb])
      else
        mergeGoP le sz el er hel her pl (pr + 1) (po + 1) (by lia) hpl (by lia)
          (b.set po y (by lia)) (by rw [PairBuf.size_set, hb])
    else copyLoopP pl po el hel (by lia) b hb
  else ⟨b, hb⟩
termination_by (el - pl) + (er - pr)

/-- `sortSmall` on a buffer of pairs, comparing the first components with `le`. -/
@[inline] def sortSmallP (le : α → α → Bool) (sz lo n : Nat) (hlo : lo + n ≤ sz)
    (b : PairBuf α β) (hb : size b.fst = sz) : {c : PairBuf α β // size c.fst = sz} :=
  if h3 : n = 3 then
    let x := b.get lo (by lia)
    let y := b.get (lo + 1) (by lia)
    let z := b.get (lo + 2) (by lia)
    let w (x y z : α × β) : {c : PairBuf α β // size c.fst = sz} :=
      ⟨((b.set lo x (by lia)).set (lo + 1) y (by simp only [PairBuf.size_set]; lia)).set (lo + 2) z
        (by simp only [PairBuf.size_set]; lia), by simp only [PairBuf.size_set, hb]⟩
    if le x.1 y.1 then
      if le x.1 z.1 then (if le y.1 z.1 then ⟨b, hb⟩ else w x z y) else w z x y
    else
      if le y.1 z.1 then (if le x.1 z.1 then w y x z else w y z x) else w z y x
  else if h2 : n = 2 then
    let x := b.get lo (by lia)
    let y := b.get (lo + 1) (by lia)
    if le x.1 y.1 then ⟨b, hb⟩
    else ⟨(b.set lo y (by lia)).set (lo + 1) x (by simp only [PairBuf.size_set]; lia),
      by simp only [PairBuf.size_set, hb]⟩
  else ⟨b, hb⟩

/-- `scanLe` on a buffer of pairs, comparing the first components with `le`. -/
@[specialize] def scanLeP (le : α → α → Bool) (b : PairBuf α β) (y : α × β) (e : Nat)
    (he : e ≤ size b.fst) (i : Nat) : Nat :=
  if h : i < e then
    if le (b.get i (by lia)).1 y.1 then scanLeP le b y e he (i + 1) else i
  else i
termination_by e - i

theorem scanLeP_bounds (le : α → α → Bool) (b : PairBuf α β) (y : α × β) (e : Nat)
    (he : e ≤ size b.fst) (i : Nat) (hi : i ≤ e) :
    i ≤ scanLeP le b y e he i ∧ scanLeP le b y e he i ≤ e := by
  fun_induction scanLeP le b y e he i with
  | case1 i h hle ih => have := ih (by lia); lia
  | case2 i h hle => lia
  | case3 i h => lia

/-- `mergeFrom` on a buffer of pairs. -/
@[inline] def mergeFromP (le : α → α → Bool) (s sz lo n p : Nat) (h4 : 4 ≤ n) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (hp1 : lo ≤ p) (hp2 : p ≤ lo + (n + 1) / 2) (c : PairBuf α β)
    (hc : size c.fst = sz) : {c : PairBuf α β // size c.fst = sz} :=
  let c3 := copyLoopP p s (lo + (n + 1) / 2) (by lia) (by lia) c hc
  mergeGoP le sz (s + (lo + (n + 1) / 2 - p)) (lo + n) (by lia) (by lia) s (lo + (n + 1) / 2) p
    (by lia) (by lia) (by lia) c3.1 c3.2

/-- `mergeHalves` on a buffer of pairs. -/
@[inline] def mergeHalvesP (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (c : PairBuf α β) (hc : size c.fst = sz) :
    {c : PairBuf α β // size c.fst = sz} :=
  let y := c.get (lo + (n + 1) / 2) (by rw [hc]; lia)
  if lawful && le (c.get (lo + (n + 1) / 2 - 1) (by rw [hc]; lia)).1 y.1 then ⟨c, hc⟩
  else
    have hp := scanLeP_bounds le c y (lo + (n + 1) / 2) (by rw [hc]; lia) lo
      (Nat.le_add_right lo ((n + 1) / 2))
    mergeFromP le s sz lo n (scanLeP le c y (lo + (n + 1) / 2) (by rw [hc]; lia) lo) h4 hn hsn
      hp.1 hp.2 c hc

/-- `sortSeg` on a buffer of pairs, comparing the first components with `le`. -/
@[specialize] def sortSegP (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (h4 : 4 ≤ n)
    (hn : lo + n ≤ s) (hsn : s + (n + 1) / 2 ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    {c : PairBuf α β // size c.fst = sz} :=
  let m := (n + 1) / 2
  let c1 : {c : PairBuf α β // size c.fst = sz} :=
    if h : 4 ≤ m then
      sortSegP le lawful s sz lo m h (by lia) (by lia) b hb
    else sortSmallP le sz lo m (by lia) b hb
  let c2 : {c : PairBuf α β // size c.fst = sz} :=
    if h : 4 ≤ n - m then
      sortSegP le lawful s sz (lo + m) (n - m) h (by lia) (by lia) c1.1 c1.2
    else sortSmallP le sz (lo + m) (n - m) (by lia) c1.1 c1.2
  mergeHalvesP le lawful s sz lo n h4 hn hsn c2.1 c2.2
termination_by n
decreasing_by all_goals lia

/-- `reverseLoop` on a buffer of pairs. -/
@[specialize] def reverseLoopP {sz : Nat} (i j : Nat) (hj : j < sz) (b : PairBuf α β)
    (hb : size b.fst = sz) : {c : PairBuf α β // size c.fst = sz} :=
  if h : i < j then
    let x := b.get i (by lia)
    let y := b.get j (by lia)
    reverseLoopP (i + 1) (j - 1) (by lia) ((b.set i y (by lia)).set j x
      (by simp only [PairBuf.size_set]; lia)) (by simp only [PairBuf.size_set, hb])
  else ⟨b, hb⟩
termination_by j - i

/-- `sortSeg'` on a buffer of pairs. -/
@[inline] def sortSegP' (le : α → α → Bool) (lawful : Bool) (s sz lo n : Nat) (hn : lo + n ≤ s)
    (hsn : s + (n + 1) / 2 ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    {c : PairBuf α β // size c.fst = sz} :=
  if lawful && chainLe le b.fst (lo + n) (by rw [hb]; lia) lo then ⟨b, hb⟩
  else if h0 : 0 < n ∧ (lawful && chainGt le b.fst (lo + n) (by rw [hb]; lia) lo) = true then
    reverseLoopP lo (lo + n - 1) (by lia) b hb
  else if h : 4 ≤ n then sortSegP le lawful s sz lo n h hn hsn b hb
  else sortSmallP le sz lo n (by lia) b hb

/-- `sortSegs` on a buffer of pairs, comparing the first components with `le`. -/
@[inline] def sortSegsP (le : α → α → Bool) (lawful : Bool) (s sz cnt L : Nat)
    (hs : cnt * L ≤ s) (hsz : s + (L + 1) / 2 ≤ sz) (b : PairBuf α β) (hb : size b.fst = sz) :
    {c : PairBuf α β // size c.fst = sz} :=
  ufold cnt (fun p hp c => sortSegP' le lawful s sz (p * L) L
    (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L hp) hs) hsz c.1 c.2) ⟨b, hb⟩

end Pairs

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

/-- Sorts every lane of a buffer of `outer * L * inner` entries (lane `(q, r)` is made of the
entries at `lanePos L inner q r k` for `k < L`) with `List.mergeSort` for the comparison `le`.
The lanes are gathered one after the other in a work buffer, with scratch space after them (when
`inner = 1` the lanes are already one after the other), sorted there, and scattered back. With
`lawful`, for a total preorder, the merges of runs already in order are skipped. -/
@[specialize] def sortLanes (le : α → α → Bool) (lawful : Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : Buf α :=
  if h0 : size b = 0 then b
  else
    let x0 := get b 0 (by lia)
    have hB : outer * inner * L ≤ size b := Nat.le_of_eq (by rw [hb, Nat.mul_right_comm])
    let w : {w : Buf α // size w = size b + (L + 1) / 2} :=
      if inner = 1 then ⟨pushN b x0 ((L + 1) / 2), size_pushN ..⟩
      else ⟨pushN (gatherLanes outer L inner b hb) x0 ((L + 1) / 2), by
        rw [size_pushN, gatherLanes, size_ofFn2', hb, Nat.mul_right_comm]⟩
    let w := sortSegs (fun _ => le) lawful (size b) (size b + (L + 1) / 2) (outer * inner) L hB
      (Nat.le_refl _) w.1 w.2
    if inner = 1 then prefixBuf w.1 (size b) (by rw [w.2]; lia)
    else scatterLanes outer L inner w.1 (by rw [w.2]; exact Nat.le_trans hB (Nat.le_add_right _ _))

/-- The positions of the entries of every lane of a buffer of `outer * L * inner` entries (see
`sortLanes`), in the order of `List.mergeSort` for the comparison `le`: `argsortList`. The entries of
every lane are sorted together with their positions `0, …, L - 1` (`Storage.pair`), comparing the
entries. With `lawful`, for a total preorder, the merges of runs already in order are skipped. -/
@[specialize] def argsortLanes (le : α → α → Bool) (lawful : Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : Buf Nat :=
  if h0 : size b = 0 then empty 0
  else
    let x0 := get b 0 (by lia)
    have hB : outer * inner * L ≤ size b := Nat.le_of_eq (by rw [hb, Nat.mul_right_comm])
    let v : {v : Buf α // size v = size b} :=
      if inner = 1 then ⟨b, rfl⟩
      else ⟨gatherLanes outer L inner b hb, by rw [gatherLanes, size_ofFn2', hb, Nat.mul_right_comm]⟩
    let idx : Buf Nat := ofFn2 (outer * inner) L (fun _ _ => ()) (fun _ k _ => k)
    let w : PairBuf α Nat := ⟨pushN v.1 x0 ((L + 1) / 2), pushN idx 0 ((L + 1) / 2), by
      rw [size_pushN, size_pushN, v.2, size_ofFn2', hb, Nat.mul_right_comm]⟩
    let w := sortSegsP le lawful (size b) (size b + (L + 1) / 2) (outer * inner) L hB
      (Nat.le_refl _) w (by rw [size_pushN, v.2])
    have hw : size w.1.snd = size b + (L + 1) / 2 := by rw [← w.1.size_eq]; exact w.2
    if inner = 1 then prefixBuf w.1.snd (size b) (by rw [hw]; lia)
    else scatterLanes outer L inner w.1.snd (by rw [hw]; exact Nat.le_trans hB (Nat.le_add_right _ _))

theorem size_scatterLanes (outer L inner : Nat) (w : Buf α) (hw : outer * inner * L ≤ size w) :
    size (scatterLanes outer L inner w hw) = outer * L * inner := by
  simp [scatterLanes, size_ofFn2']

theorem size_sortLanes (le : α → α → Bool) (lawful : Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : size (sortLanes le lawful outer L inner b hb) = size b := by
  unfold sortLanes
  split
  · rfl
  · dsimp only
    split
    · exact size_ofFn _ _
    · rw [size_scatterLanes, hb]

theorem size_argsortLanes (le : α → α → Bool) (lawful : Bool) (outer L inner : Nat) (b : Buf α)
    (hb : size b = outer * L * inner) : size (argsortLanes le lawful outer L inner b hb) = size b := by
  unfold argsortLanes
  split
  · rename_i h; simp [size_eq, ← h]
  · dsimp only
    split
    · exact size_ofFn _ _
    · rw [size_scatterLanes, hb]

end Storage

end Numeric
