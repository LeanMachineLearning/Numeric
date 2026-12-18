/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Storage
public import Numeric.Properties.Storage

/-!
# Reducing and scanning buffers

The kernels of the reductions of `Numeric.NDArray.Reduce` and of the cumulative folds and the
positions of the best entries of `Numeric.NDArray.Statistics`, on buffers, with the folds of lists
that specify them. Their properties are in `Numeric.Properties.Storage.Reduce`.

* `Storage.reduceBlock` reduces a buffer viewed as `outer` blocks of `n` slices of `inner` entries
  along the slices, in place in an output buffer, reading the buffer in order: when `inner = 1`,
  each fiber is contiguous and folded by a `USize` loop over its positions (`Storage.foldRange`);
  otherwise the slices of a block are added to the block of the output four at a time
  (`Storage.accumRow4`), then one at a time (`Storage.accumRow`).
* `Storage.scanBlock` scans the columns of the blocks of rows of a buffer in place, keeping the
  running value in a register along a contiguous axis (`Storage.scanLoop`).
* `Storage.argRange` gives the position of the best entry of a range of a buffer, by `argBestList`.
* `Storage.foldFirstUntilRange` folds a range of a buffer from its first entry, by
  `foldFirstList`, skipping the runs of entries that leave the running value unchanged and stopping
  once no entry can change it.

The scans of `argRange` and `foldFirstUntilRange` look for the next entry that changes the result,
four entries at a time (`Storage.skipRun`): the tests do not depend on each other, so that the scan
is not slowed down by the latency of the comparisons, and the running value is only updated when an
entry changes it.
-/

public section

universe u v w

namespace Numeric

/-! ### Folds of lists -/

section Lists

variable {α : Type u}

/-- Folds `f` over a list from its first element, or returns `init` for the empty list. This is the
order of NumPy's reductions and accumulations without an initial value (`NDArray.foldFirst`). -/
@[expose] def foldFirstList (f : α → α → α) (init : α) : List α → α
  | [] => init
  | x :: xs => xs.foldl f x

/-- The step of `argBestList`: the state is the position of the best element so far, the best
element so far, and the position of the next element. -/
@[expose] def argBestStep (better : α → α → Bool) (acc : Nat × α × Nat) (y : α) : Nat × α × Nat :=
  if better y acc.2.1 then (acc.2.2, y, acc.2.2 + 1) else (acc.1, acc.2.1, acc.2.2 + 1)

/-- The position of the best element of a list: scanning from the first element, an element `y`
replaces the best element `b` so far when `better y b`. `0` for the empty list. -/
@[expose] def argBestList (better : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (xs.foldl (argBestStep better) (0, x, 1)).1

end Lists

/-! ### Reductions -/

namespace Storage

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- Folds `op` over the entries of `b` at the positions `lo, lo + 1, …, lo + len - 1`, counting
with a `USize` that runs over the positions themselves (`foldRange_eq`). -/
@[inline] def foldRange {δ : Type w} (op : δ → α → δ) (init : δ) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) : δ :=
  if hn : lo + len < USize.size then
    uloop (lo + len) (lo + len).toUSize (USize.toNat_ofNat_of_lt' hn)
      (fun p hp acc => op acc (get b p (by lia))) lo.toUSize init
  else Nat.fold len (fun r _ acc => op acc (get b (lo + r) (by lia))) init

/-- One step of `accumRow`: replaces `out[q]` by `op q out[q] b[p]`. -/
@[inline] def accumStep {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α) (q p : Nat)
    (hq : q < N) (hp : p < size b) (out : {c : Buf β // size c = N}) :
    {c : Buf β // size c = N} :=
  ⟨set out.1 q (op q hq (get out.1 q (by rw [out.2]; exact hq)) (get b p hp))
    (by rw [out.2]; exact hq), by rw [size_set, out.2]⟩

/-- The loop of `accumRow`, with `USize` counters: `accumStep` at the positions `q, q + 1, …` below
`qEnd` of `out` and `p, p + 1, …` of `b` (`accumLoop_eq_fold`). -/
@[specialize] def accumLoop {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qEnd : USize) (hqEnd : qEnd.toNat ≤ N) (hb : size b < USize.size) (q p : USize)
    (hp : p.toNat + (qEnd.toNat - q.toNat) ≤ size b) (out : {c : Buf β // size c = N}) :
    {c : Buf β // size c = N} :=
  if h : q < qEnd then
    have hq : q.toNat < qEnd.toNat := USize.lt_iff_toNat_lt.1 h
    accumLoop op b qEnd hqEnd hb (q + 1) (p + 1) (by
        rw [USize.toNat_add_one_of_lt (by have := qEnd.toNat_lt_size; lia),
          USize.toNat_add_one_of_lt (by lia)]
        lia)
      (accumStep op b q.toNat p.toNat (by lia) (by lia) out)
  else out
termination_by qEnd.toNat - q.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by have := qEnd.toNat_lt_size; lia)]
  lia

/-- One step of `accumRow4`: replaces `out[q]` by the fold of `op q` from it over the entries of
`b` at the positions `p₀`, `p₁`, `p₂`, `p₃`. -/
@[inline] def accumStep4 {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (q p₀ p₁ p₂ p₃ : Nat) (hq : q < N) (h₀ : p₀ < size b) (h₁ : p₁ < size b) (h₂ : p₂ < size b)
    (h₃ : p₃ < size b) (out : {c : Buf β // size c = N}) : {c : Buf β // size c = N} :=
  ⟨set out.1 q (op q hq (op q hq (op q hq (op q hq (get out.1 q (by rw [out.2]; exact hq))
      (get b p₀ h₀)) (get b p₁ h₁)) (get b p₂ h₂)) (get b p₃ h₃))
    (by rw [out.2]; exact hq), by rw [size_set, out.2]⟩

/-- The loop of `accumRow4`, with `USize` counters: `accumStep4` at the positions `q, q + 1, …`
below `qEnd` of `out`, reading `b` at `p + i`, `p + i + d`, `p + i + 2 * d` and `p + i + 3 * d`
(`accumLoop4_eq_fold`). -/
@[specialize] def accumLoop4 {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qEnd : USize) (hqEnd : qEnd.toNat ≤ N) (hb : size b < USize.size) (d q p : USize)
    (hp : p.toNat + (qEnd.toNat - q.toNat) + 3 * d.toNat ≤ size b)
    (out : {c : Buf β // size c = N}) : {c : Buf β // size c = N} :=
  if h : q < qEnd then
    have hq : q.toNat < qEnd.toNat := USize.lt_iff_toNat_lt.1 h
    have h₁ : (p + d).toNat = p.toNat + d.toNat := USize.toNat_add_of_lt (by lia)
    have h₂ : (p + d + d).toNat = p.toNat + d.toNat + d.toNat := by
      rw [USize.toNat_add_of_lt (by lia), h₁]
    have h₃ : (p + d + d + d).toNat = p.toNat + d.toNat + d.toNat + d.toNat := by
      rw [USize.toNat_add_of_lt (by lia), h₂]
    accumLoop4 op b qEnd hqEnd hb d (q + 1) (p + 1) (by
        rw [USize.toNat_add_one_of_lt (by have := qEnd.toNat_lt_size; lia),
          USize.toNat_add_one_of_lt (by lia)]
        lia)
      (accumStep4 op b q.toNat p.toNat (p + d).toNat (p + d + d).toNat (p + d + d + d).toNat
        (by lia) (by lia) (by lia) (by lia) (by lia) out)
  else out
termination_by qEnd.toNat - q.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by have := qEnd.toNat_lt_size; lia)]
  lia

/-- Replaces the entries of `out` at the positions `qb + i`, for `i < len`, by the fold of
`op (qb + i)` from them over the entries of `b` at the positions `pb + i + j * d`, `j < 4`: four
slices of `b` added at once (`accumRow4_eq_fold`). -/
@[inline] def accumRow4 {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qb pb len d : Nat) (hq : qb + len ≤ N) (hp : pb + len + 3 * d ≤ size b)
    (out : {c : Buf β // size c = N}) : {c : Buf β // size c = N} :=
  if h : size b < USize.size ∧ qb + len < USize.size then
    accumLoop4 op b (qb + len).toUSize (by rw [USize.toNat_ofNat_of_lt' h.2]; exact hq) h.1
      d.toUSize qb.toUSize pb.toUSize (by
        rw [USize.toNat_ofNat_of_lt' h.2, USize.toNat_ofNat_of_lt' (by lia),
          USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia)]
        lia) out
  else Nat.fold len (fun i _ out => accumStep4 op b (qb + i) (pb + i) (pb + i + d) (pb + i + d + d)
    (pb + i + d + d + d) (by lia) (by lia) (by lia) (by lia) (by lia) out) out

/-- Replaces the entries of `out` at the positions `qb + i`, for `i < len`, by
`op (qb + i) out[qb + i] b[pb + i]`, in place when `out` is not shared (`accumRow_eq_fold`). -/
@[inline] def accumRow {N : Nat} (op : (q : Nat) → q < N → β → α → β) (b : Buf α)
    (qb pb len : Nat) (hq : qb + len ≤ N) (hp : pb + len ≤ size b)
    (out : {c : Buf β // size c = N}) : {c : Buf β // size c = N} :=
  if h : size b < USize.size ∧ qb + len < USize.size then
    accumLoop op b (qb + len).toUSize (by rw [USize.toNat_ofNat_of_lt' h.2]; exact hq) h.1
      qb.toUSize pb.toUSize (by
        rw [USize.toNat_ofNat_of_lt' h.2, USize.toNat_ofNat_of_lt' (by lia),
          USize.toNat_ofNat_of_lt' (by lia)]
        lia) out
  else Nat.fold len (fun i _ out => accumStep op b (qb + i) (pb + i) (by lia) (by lia) out) out

/-- The step of `reduceBlock` for block `o` when `inner = 1`: the entry `o` of `out` becomes the
fold of `op o` from it over the entries `r0, …, r0 + cnt - 1` of slice `o` of `b`. -/
@[inline] def reduceRowStep (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (h1 : inner = 1) (o : Nat) (ho : o < outer)
    (out : {c : Buf β // size c = outer * inner}) : {c : Buf β // size c = outer * inner} :=
  have ho' : o < outer * inner := by rw [h1, Nat.mul_one]; exact ho
  ⟨set out.1 o
    (foldRange (op o ho') (get out.1 o (by rw [out.2]; exact ho')) b (o * n + r0) cnt (by
      have := Nat.mul_add_add_le_mul_of_lt_of_add_le ho hr
      rw [h1, Nat.mul_one] at hb
      lia))
    (by rw [out.2]; exact ho'), by rw [size_set, out.2]⟩

/-- The step of `reduceBlock` for slice `r0 + r` of block `o`: adds the slice to block `o` of
`out` with `op`. -/
@[inline] def reduceSliceStep (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (o : Nat) (ho : o < outer) (r : Nat) (hr' : r < cnt)
    (out : {c : Buf β // size c = outer * inner}) : {c : Buf β // size c = outer * inner} :=
  accumRow op b (o * inner) ((o * n + (r0 + r)) * inner) inner (Nat.mul_add_le_mul_of_lt ho)
    (Nat.le_trans (Nat.mul_add_mul_add_le_mul_mul ho (by lia)) hb) out

/-- The step of `reduceBlock` for the slices `r0 + 4 * g, …, r0 + 4 * g + 3` of block `o`: adds
the four slices to block `o` of `out` with `op`, in one pass. -/
@[inline] def reduceQuadStep (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (o : Nat) (ho : o < outer) (g : Nat) (hg : g < cnt / 4)
    (out : {c : Buf β // size c = outer * inner}) : {c : Buf β // size c = outer * inner} :=
  accumRow4 op b (o * inner) ((o * n + (r0 + 4 * g)) * inner) inner inner (Nat.mul_add_le_mul_of_lt ho)
    (by
      have h4 : 4 * g + 4 ≤ cnt := by
        have := Nat.div_add_mod cnt 4
        have := Nat.mod_lt cnt (show 0 < 4 by lia)
        lia
      have := Nat.mul_add_mul_add_le_mul_mul (inner := inner) ho (show r0 + 4 * g + 3 < n by lia)
      rw [show o * n + (r0 + 4 * g + 3) = o * n + (r0 + 4 * g) + 3 by lia, Nat.add_mul] at this
      lia) out

/-- A reduction of `b`, viewed as `outer` blocks of `n` slices of `inner` entries, along the
slices: the entry `q = o * inner + i` of `out` becomes the fold of `op q` from `out[q]` over the
entries `i` of the slices `r0, …, r0 + cnt - 1` of block `o` (`toArray_reduceBlock`). It is
computed in place in `out`, reading `b` in order: along the slices when `inner = 1`, otherwise
adding the slices one by one to the block of `out`. -/
@[inline] def reduceBlock (outer n inner r0 cnt : Nat)
    (op : (q : Nat) → q < outer * inner → β → α → β) (b : Buf α) (hr : r0 + cnt ≤ n)
    (hb : outer * n * inner ≤ size b) (out : Buf β) (hout : size out = outer * inner) : Buf β :=
  if h1 : inner = 1 then
    (ufold outer (reduceRowStep outer n inner r0 cnt op b hr hb h1)
      (⟨out, hout⟩ : {c : Buf β // size c = outer * inner})).1
  else
    (ufold outer (fun o ho out =>
        ufold (cnt % 4) (fun r hr' => reduceSliceStep outer n inner r0 cnt op b hr hb o ho
            (cnt / 4 * 4 + r) (by have := Nat.div_add_mod cnt 4; lia))
          (ufold (cnt / 4) (reduceQuadStep outer n inner r0 cnt op b hr hb o ho) out))
      (⟨out, hout⟩ : {c : Buf β // size c = outer * inner})).1

end Storage

/-! ### Kernels of the cumulative folds -/

namespace Storage

variable {α : Type u} [Storage α]

/-- One step of `shiftRange`: replaces `out[q]` by `f out[p] out[q]`. -/
@[inline] def shiftStep {N : Nat} (f : α → α → α) (q p : Nat) (hq : q < N) (hp : p < N)
    (out : {c : Buf α // size c = N}) : {c : Buf α // size c = N} :=
  ⟨set out.1 q (f (get out.1 p (by rw [out.2]; exact hp)) (get out.1 q (by rw [out.2]; exact hq)))
    (by rw [out.2]; exact hq), by rw [size_set, out.2]⟩

/-- The loop of `shiftRange`, with `USize` counters: `shiftStep` at the positions `q, q + 1, …`
below `qEnd`, reading the positions `p, p + 1, …` (`shiftLoop_eq_fold`). -/
@[specialize] def shiftLoop {N : Nat} (f : α → α → α) (hN : N < USize.size) (qEnd : USize)
    (hqEnd : qEnd.toNat ≤ N) (q p : USize) (hp : p.toNat + (qEnd.toNat - q.toNat) ≤ N)
    (out : {c : Buf α // size c = N}) : {c : Buf α // size c = N} :=
  if h : q < qEnd then
    have hq : q.toNat < qEnd.toNat := USize.lt_iff_toNat_lt.1 h
    shiftLoop f hN qEnd hqEnd (q + 1) (p + 1) (by
        rw [USize.toNat_add_one_of_lt (by lia), USize.toNat_add_one_of_lt (by lia)]
        lia)
      (shiftStep f q.toNat p.toNat (by lia) (by lia) out)
  else out
termination_by qEnd.toNat - q.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by lia)]
  lia

/-- The loop of `shiftRange` when it scans the range (`pb + 1 = qb`), with a `USize` counter:
the entry written last is kept in `acc` instead of being read back (`scanLoop_eq_fold`). -/
@[specialize] def scanLoop {N : Nat} (f : α → α → α) (hN : N < USize.size) (qEnd : USize)
    (hqEnd : qEnd.toNat ≤ N) (q : USize) (acc : α) (out : {c : Buf α // size c = N}) :
    {c : Buf α // size c = N} :=
  if h : q < qEnd then
    have hq : q.toNat < qEnd.toNat := USize.lt_iff_toNat_lt.1 h
    let acc' := f acc (get out.1 q.toNat (by rw [out.2]; lia))
    scanLoop f hN qEnd hqEnd (q + 1) acc'
      ⟨set out.1 q.toNat acc' (by rw [out.2]; lia), by rw [size_set, out.2]⟩
  else out
termination_by qEnd.toNat - q.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by lia)]
  lia

/-- For `i < len` in order, replaces `out[qb + i]` by `f out[pb + i] out[qb + i]`, in place when
`out` is not shared (`shiftRange_eq_fold`). With `pb < qb`, it reads entries it has already
replaced: with `pb + 1 = qb`, it scans the range (`scanLoop`). -/
@[inline] def shiftRange {N : Nat} (f : α → α → α) (qb pb len : Nat) (hq : qb + len ≤ N)
    (hp : pb + len ≤ N) (out : {c : Buf α // size c = N}) : {c : Buf α // size c = N} :=
  if hN : N < USize.size then
    if hs : pb + 1 = qb ∧ 0 < len then
      scanLoop f hN (qb + len).toUSize (by rw [USize.toNat_ofNat_of_lt' (by lia)]; exact hq)
        qb.toUSize (get out.1 pb (by rw [out.2]; lia)) out
    else
      shiftLoop f hN (qb + len).toUSize (by rw [USize.toNat_ofNat_of_lt' (by lia)]; exact hq)
        qb.toUSize pb.toUSize (by
          rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia),
            USize.toNat_ofNat_of_lt' (by lia)]
          lia) out
  else Nat.fold len (fun i _ out => shiftStep f (qb + i) (pb + i) (by lia) (by lia) out) out

/-- The step of `scanBlock` for block `o`: a single `shiftRange` over the rows
`tStart, …, L - 1` of the block, since the entry above an entry is `inner` positions before it. -/
@[inline] def scanBlockStep (f : α → α → α) (outer L inner tStart : Nat) (o : Nat) (ho : o < outer)
    (out : {c : Buf α // size c = outer * L * inner}) : {c : Buf α // size c = outer * L * inner} :=
  if h : tStart < L then
    shiftRange f ((o * L + tStart) * inner) ((o * L + (tStart - 1)) * inner)
      ((L - tStart) * inner) (Nat.mul_add_mul_add_mul_le_mul_mul ho (by lia)) (Nat.mul_add_mul_add_mul_le_mul_mul ho (by lia)) out
  else out

/-- The scans along the rows of `out`, in place, viewed as `outer` blocks of `L` rows of `inner`
entries: in each block, the entries of the rows `tStart, …, L - 1` are replaced in order by `f` of
the entry above them, in the previous row, and themselves (`toArray_scanBlock`). -/
@[inline] def scanBlock (f : α → α → α) (outer L inner tStart : Nat) (_ht : 1 ≤ tStart)
    (out : Buf α) (hout : size out = outer * L * inner) : Buf α :=
  (ufold outer (scanBlockStep f outer L inner tStart)
    (⟨out, hout⟩ : {c : Buf α // size c = outer * L * inner})).1

theorem size_scanBlock (f : α → α → α) (outer L inner tStart : Nat) (ht : 1 ≤ tStart)
    (out : Buf α) (hout : size out = outer * L * inner) :
    size (scanBlock f outer L inner tStart ht out hout) = outer * L * inner := by
  unfold scanBlock
  exact Subtype.property (p := fun c => size c = outer * L * inner) _

/-! ### Runs of entries -/

/-- The first position from `p` on, below `pEnd`, of an entry of `b` that `skip` rejects, or `pEnd`
if `skip` accepts all of them, testing one entry at a time (`skipRun1_spec`). -/
@[specialize] def skipRun1 (skip : α → Bool) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b)
    (p : USize) : USize :=
  if h : p < pEnd then
    have hp : p.toNat < pEnd.toNat := USize.lt_iff_toNat_lt.1 h
    if skip (uget b p (by lia)) then skipRun1 skip b pEnd hEnd (p + 1) else p
  else p
termination_by pEnd.toNat - p.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
  lia

theorem skipRun1_bounds (skip : α → Bool) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p : USize), p.toNat + k = pEnd.toNat →
      p.toNat ≤ (skipRun1 skip b pEnd hEnd p).toNat ∧
        (skipRun1 skip b pEnd hEnd p).toNat ≤ pEnd.toNat
  | 0, p, hk => by
    rw [skipRun1]
    have h : ¬ p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte]
    lia
  | k + 1, p, hk => by
    rw [skipRun1]
    have h : p < pEnd := by rw [USize.lt_iff_toNat_lt]; lia
    have hp1 : (p + 1).toNat = p.toNat + 1 :=
      USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    split
    · have := skipRun1_bounds skip b pEnd hEnd k (p + 1) (by lia)
      lia
    · lia

/-- The first position from `p` on, below `pEnd`, of an entry of `b` that `skip` rejects, or `pEnd`
if `skip` accepts all of them (`skipRun_spec`): while four entries remain, the four tests are
computed together, without branches between them (`strictAnd`), then `skipRun1` finds the position
in the last group. -/
@[specialize] def skipRun (skip : α → Bool) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b)
    (p : USize) (hp : p.toNat ≤ pEnd.toNat) : USize :=
  if h : 4 ≤ pEnd - p then
    have h4 : p.toNat + 4 ≤ pEnd.toNat := by
      have h' := USize.le_iff_toNat_le.1 h
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 hp)] at h'
      simp only [USize.reduceToNat] at h'
      lia
    have := pEnd.toNat_lt_size
    have e : ∀ k : USize, k.toNat ≤ 4 → (p + k).toNat = p.toNat + k.toNat := fun k hk => by
      rw [USize.toNat_add_of_lt (by lia)]
    if strictAnd
        (strictAnd (skip (uget b p (by lia)))
          (skip (uget b (p + 1) (by rw [e 1 (by simp)]; simp only [USize.reduceToNat]; lia))))
        (strictAnd (skip (uget b (p + 2) (by rw [e 2 (by simp)]; simp only [USize.reduceToNat]; lia)))
          (skip (uget b (p + 3) (by rw [e 3 (by simp)]; simp only [USize.reduceToNat]; lia)))) then
      skipRun skip b pEnd hEnd (p + 4) (by rw [e 4 (by simp)]; simp only [USize.reduceToNat]; lia)
    else skipRun1 skip b pEnd hEnd p
  else skipRun1 skip b pEnd hEnd p
termination_by pEnd.toNat - p.toNat
decreasing_by
  have := pEnd.toNat_lt_size
  rw [USize.toNat_add_of_lt (by simp only [USize.reduceToNat]; lia)]
  simp only [USize.reduceToNat]
  lia

theorem skipRun_bounds (skip : α → Bool) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b) :
    ∀ (k : Nat) (p : USize) (hp : p.toNat ≤ pEnd.toNat), p.toNat + k = pEnd.toNat →
      p.toNat ≤ (skipRun skip b pEnd hEnd p hp).toNat ∧
        (skipRun skip b pEnd hEnd p hp).toNat ≤ pEnd.toNat := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro p hp hk
    rw [skipRun]
    split
    · rename_i h
      have h' := USize.le_iff_toNat_le.1 h
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.2 hp)] at h'
      simp only [USize.reduceToNat] at h'
      have hs := pEnd.toNat_lt_size
      have e4 : (p + 4).toNat = p.toNat + 4 := by
        rw [USize.toNat_add_of_lt (by simp only [USize.reduceToNat]; lia)]
        simp only [USize.reduceToNat]
      dsimp only
      split
      · have := ih (k - 4) (by lia) (p + 4) (by rw [e4]; lia) (by rw [e4]; lia)
        lia
      · exact skipRun1_bounds skip b pEnd hEnd k p hk
    · exact skipRun1_bounds skip b pEnd hEnd k p hk

/-! ### Folds with runs of unchanged entries -/

/-- Folds `f` over the entries of `b` at the positions `p, …, pEnd - 1`, from `acc`, as `uloop`
does (`foldUntilLoop_eq_uloop`): the runs of entries `x` with `skip acc x`, which `f` leaves
unchanged, are skipped (`skipRun`), and the fold stops once `stop acc`, after which `f` leaves the
running value unchanged. -/
@[specialize] def foldUntilLoop {δ : Type w} (f : δ → α → δ) (skip : δ → α → Bool) (stop : δ → Bool)
    (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b) (p : USize)
    (hp : p.toNat ≤ pEnd.toNat) (acc : δ) : δ :=
  if stop acc then acc
  else if h : skipRun (skip acc) b pEnd hEnd p hp < pEnd then
    foldUntilLoop f skip stop b pEnd hEnd (skipRun (skip acc) b pEnd hEnd p hp + 1)
      (by
        have := USize.lt_iff_toNat_lt.1 h
        rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
        lia)
      (f acc (uget b (skipRun (skip acc) b pEnd hEnd p hp) (by
        have := USize.lt_iff_toNat_lt.1 h
        lia)))
  else acc
termination_by pEnd.toNat - p.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  have := skipRun_bounds (skip acc) b pEnd hEnd (pEnd.toNat - p.toNat) p hp (by lia)
  rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
  lia

/-- Folds `f` over the entries after the first one of the range `lo, …, lo + len - 1` of `b`,
starting from the first one, or returns `init` if the range is empty: `foldFirstList` of the range
(`foldFirstUntilRange_eq`), computed by `foldUntilLoop`, which skips the entries `x` with
`skip acc x` and stops once `stop acc`. -/
@[inline] def foldFirstUntilRange (f : α → α → α) (skip : α → α → Bool) (stop : α → Bool)
    (init : α) (b : Buf α) (lo len : Nat) (h : lo + len ≤ size b) : α :=
  if hlen : 0 < len then
    if hs : lo + len < USize.size then
      foldUntilLoop f skip stop b (lo + len).toUSize (by rw [USize.toNat_ofNat_of_lt' hs]; exact h)
        (lo + 1).toUSize
        (by rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' hs]; lia)
        (get b lo (by lia))
    else Nat.fold (len - 1) (fun r _ acc => f acc (get b (lo + 1 + r) (by lia))) (get b lo (by lia))
  else init

/-! ### Positions of the best entries -/

/-- The position in `b` of the best entry at the positions `p, …, pEnd - 1`, scanning from the
best entry `best` so far, at the position `bp`: an entry `x` replaces it when `better x best`. The
loop keeps the best entry and its position as `USize` and unboxed values (`argLoop_eq_foldl`). This
is the specification of `argUntilLoop`, which computes it. -/
@[specialize] def argLoop (better : α → α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) (p bp : USize) (best : α) : USize :=
  if h : p < pEnd then
    have hp : p.toNat < pEnd.toNat := USize.lt_iff_toNat_lt.1 h
    let x := get b p.toNat (by lia)
    if better x best then argLoop better b pEnd hEnd (p + 1) p x
    else argLoop better b pEnd hEnd (p + 1) bp best
  else bp
termination_by pEnd.toNat - p.toNat
decreasing_by
  all_goals
    rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
    lia

/-- `argLoop`, skipping the runs of entries that are not better than the best entry so far
(`skipRun`), and stopping at a best entry `x` with `stop x`, than which no entry is better
(`argUntilLoop_eq_argLoop`). -/
@[specialize] def argUntilLoop (better : α → α → Bool) (stop : α → Bool) (b : Buf α) (pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) (p : USize) (hp : p.toNat ≤ pEnd.toNat) (bp : USize) (best : α) :
    USize :=
  if h : skipRun (fun x => !better x best) b pEnd hEnd p hp < pEnd then
    if stop (uget b (skipRun (fun x => !better x best) b pEnd hEnd p hp) (by
        have := USize.lt_iff_toNat_lt.1 h
        lia)) then
      skipRun (fun x => !better x best) b pEnd hEnd p hp
    else
      argUntilLoop better stop b pEnd hEnd (skipRun (fun x => !better x best) b pEnd hEnd p hp + 1)
        (by
          have := USize.lt_iff_toNat_lt.1 h
          rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
          lia)
        (skipRun (fun x => !better x best) b pEnd hEnd p hp)
        (uget b (skipRun (fun x => !better x best) b pEnd hEnd p hp) (by
          have := USize.lt_iff_toNat_lt.1 h
          lia))
  else bp
termination_by pEnd.toNat - p.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  have := skipRun_bounds (fun x => !better x best) b pEnd hEnd (pEnd.toNat - p.toNat) p hp
    (by lia)
  rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
  lia

/-- The position, from `lo`, of the best entry of `b` at the positions `lo, …, lo + len - 1`:
`argBestList` of these entries (`argRange_eq`) when no entry is better than an entry `x` with
`stop x`, computed by `argUntilLoop`, which stops at such an entry. -/
@[inline] def argRange (better : α → α → Bool) (stop : α → Bool) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) (hlen : 0 < len) : Nat :=
  if hs : lo + len < USize.size then
    if stop (get b lo (by lia)) then 0
    else
      (argUntilLoop better stop b (lo + len).toUSize (by rw [USize.toNat_ofNat_of_lt' hs]; exact h)
        (lo + 1).toUSize
        (by rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' hs]; lia)
        lo.toUSize (get b lo (by lia))).toNat - lo
  else argBestList better (List.ofFn fun r : Fin len => get b (lo + r) (by lia))

/-- The position in `b` of the best entry at the positions `p, p + s, p + 2 * s, …` below `pEnd`,
scanning from the best entry `best` so far, at the position `bp`: an entry `x` replaces it when
`better x best`. As `argLoop`, with a step `s` (`argLoopStride_eq_foldl`). -/
@[specialize] def argLoopStride (better : α → α → Bool) (b : Buf α) (s pEnd : USize)
    (hEnd : pEnd.toNat ≤ size b) (hs : 0 < s.toNat) (hsum : pEnd.toNat + s.toNat < USize.size)
    (p bp : USize) (best : α) : USize :=
  if h : p < pEnd then
    have hp : p.toNat < pEnd.toNat := USize.lt_iff_toNat_lt.1 h
    let x := get b p.toNat (by lia)
    if better x best then argLoopStride better b s pEnd hEnd hs hsum (p + s) p x
    else argLoopStride better b s pEnd hEnd hs hsum (p + s) bp best
  else bp
termination_by pEnd.toNat - p.toNat
decreasing_by
  all_goals
    rw [USize.toNat_add_of_lt (by lia)]
    lia

/-- The position, counted in steps of `s` from `lo`, of the best entry of `b` at the positions
`lo, lo + s, …, lo + (len - 1) * s`: `argBestList` of these entries (`argStride_eq`). This scans a
fiber of a reduction along an axis followed by `s` entries in place. -/
@[inline] def argStride (better : α → α → Bool) (b : Buf α) (lo s len : Nat)
    (h : lo + (len - 1) * s < size b) (hs : 0 < s) : Nat :=
  if hsz : size b + s < USize.size then
    ((argLoopStride better b s.toUSize (lo + (len - 1) * s + 1).toUSize
      (by rw [USize.toNat_ofNat_of_lt' (by lia)]; lia)
      (by rw [USize.toNat_ofNat_of_lt' (by lia)]; exact hs)
      (by rw [USize.toNat_ofNat_of_lt' (by lia), USize.toNat_ofNat_of_lt' (by lia)]; lia)
      (lo + s).toUSize lo.toUSize (get b lo (by lia))).toNat - lo) / s
  else argBestList better (List.ofFn fun r : Fin len => get b (lo + r * s) (by
    have : r.1 * s ≤ (len - 1) * s := Nat.mul_le_mul_right s (by have := r.2; lia)
    lia))

end Storage

end Numeric
