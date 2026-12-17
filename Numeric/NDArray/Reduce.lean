/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Pairwise
public import Numeric.NDArray.Manipulation
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# Reductions

A reduction reduces the entries of an array along some of its axes. The reduced axes are given by a
mask: a list of booleans with one entry per axis, `true` for the reduced axes.

For an output multi-index `j`, the *fiber* of `j` is the array of the entries of `a` whose kept
coordinates are `j`, indexed by their reduced coordinates. The entry of `reduce φ a m` at `j` is `φ` of the fiber of
`j` (`getElem_reduce`). The order of evaluation is part of the specification, since for floating
point numbers it determines the result. `prod` folds the fiber in row-major order from `1`. `sum`
follows NumPy's order (`Numeric.Pairwise`): the runs of `runLength m a.shape` consecutive entries
of the fiber, along the last reduced axes, are summed pairwise and added in order to `0`; when the
last axis of length other than `1` is kept, the entries are added one by one. `sum` is a
specification, computed by `sumImpl` (`sum_eq_sumImpl`, a `@[csimp]` theorem).

`sum`, `prod`, `max`, `min`, `all` and `any` are reductions, with the array API's arguments `axis` and
`keepdims`.

## Computation

Folds over the fibers (`reduceFold`, `reduceFoldFirst`) do not build the fibers. When the reduced
axes are consecutive (`blockMask`), the entries of `a` form `outer` blocks of `n` slices of `inner`
entries, and `Storage.reduceBlock` computes the result in place in an output buffer, reading the
buffer of `a` in order: along the last axes (`inner = 1`) each fiber is contiguous and folded by a
`USize` loop over its positions (`Storage.foldRange`); otherwise the slices of a block are added to
the block of the output four at a time (`Storage.accumRow4`), then one at a time
(`Storage.accumRow`). Every output entry sees the same operations, in the same order, as the fold
of its fiber (`toArray_reduceBlock`, `getElem_reduceBlockWith`). Other masks fold each fiber with
`foldAffine`. The sums (`reduceRuns`) sum the contiguous fibers of a block of trailing axes with
`Storage.sumRunsRange`, add the slices one by one along other blocks (`reduceBlockWith`), and
gather the fibers of other masks.
-/

public section

universe u v w

namespace Numeric

open Shape

/-! ### Masks -/

/-- The axes of `s` where the mask `m` is `false`: the kept axes. -/
@[expose] def keptShape : List Bool → Shape → Shape
  | false :: m, n :: s => n :: keptShape m s
  | true :: m, _ :: s => keptShape m s
  | _, _ => []

/-- The axes of `s` where the mask `m` is `true`: the reduced axes. -/
@[expose] def reducedShape : List Bool → Shape → Shape
  | false :: m, _ :: s => reducedShape m s
  | true :: m, n :: s => n :: reducedShape m s
  | _, _ => []

/-- The shape `s` with the axes where the mask `m` is `true` replaced by axes of length `1`. -/
@[expose] def keepdimsShape : List Bool → Shape → Shape
  | false :: m, n :: s => n :: keepdimsShape m s
  | true :: m, _ :: s => 1 :: keepdimsShape m s
  | _, _ => []

/-- Interleaves the kept coordinates `j` and the reduced coordinates `k` into a multi-index of the
full shape, following the mask `m`. -/
@[expose] def interleave : List Bool → List Nat → List Nat → List Nat
  | false :: m, j :: js, ks => j :: interleave m js ks
  | true :: m, js, k :: ks => k :: interleave m js ks
  | _, _, _ => []

/-- The kept coordinates of a multi-index of `keepdimsShape m s`. -/
@[expose] def dropMasked : List Bool → List Nat → List Nat
  | false :: m, j :: js => j :: dropMasked m js
  | true :: m, _ :: js => dropMasked m js
  | _, _ => []

/-- `runLength` on the mask and the shape reversed: the lengths of the reduced axes are multiplied,
the kept axes of length `1` are skipped, and the scan stops at the first kept axis of another
length. -/
@[expose] def runLengthRev : List Bool → Shape → Nat
  | true :: m, n :: s => n * runLengthRev m s
  | false :: m, 1 :: s => runLengthRev m s
  | _, _ => 1

/-- The length of the runs that NumPy sums pairwise in a reduction of an array of shape `s` along
the mask `m` (`sumRuns`): the product of the lengths of the reduced axes after the last kept axis of
length other than `1` (of all the reduced axes if there is none). NumPy's iterator drops the axes of
length `1` and merges consecutive reduced axes; its inner loop runs over the last remaining axis,
and is a reduction, summed pairwise, when that axis is reduced. When it is kept, the length is `1`:
the entries are added one by one. -/
@[expose] def runLength (m : List Bool) (s : Shape) : Nat := runLengthRev m.reverse s.reverse

theorem inBounds_interleave : {m : List Bool} → {s : Shape} → {j k : List Nat} →
    m.length = s.length → InBounds j (keptShape m s) → InBounds k (reducedShape m s) →
    InBounds (interleave m j k) s
  | [], [], [], [], _, _, _ => trivial
  | false :: m, n :: s, j :: js, ks, hl, hj, hk =>
    ⟨hj.1, inBounds_interleave (by simpa using hl) hj.2 hk⟩
  | true :: m, n :: s, js, k :: ks, hl, hj, hk =>
    ⟨hk.1, inBounds_interleave (by simpa using hl) hj hk.2⟩
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, hj, _ => by simp [keptShape] at hj
  | [], [], [], _ :: _, _, _, hk => by simp [reducedShape] at hk
  | false :: _, _ :: _, [], _, _, hj, _ => by simp [keptShape] at hj
  | true :: _, _ :: _, _, [], _, _, hk => by simp [reducedShape] at hk

theorem inBounds_dropMasked {m : List Bool} {s : Shape} {j : List Nat}
    (h : InBounds j (keepdimsShape m s)) : InBounds (dropMasked m j) (keptShape m s) := by
  induction m generalizing s j with
  | nil =>
    have : keepdimsShape [] s = [] := by cases s <;> rfl
    rw [this] at h
    cases j with
    | nil => cases s <;> simp [dropMasked, keptShape]
    | cons => simp at h
  | cons b m ih =>
    cases s with
    | nil =>
      have : keepdimsShape (b :: m) [] = [] := by cases b <;> rfl
      rw [this] at h
      cases j with
      | nil => cases b <;> simp [dropMasked, keptShape]
      | cons => simp at h
    | cons n s =>
      cases j with
      | nil => cases b <;> simp [keepdimsShape] at h
      | cons x js =>
        cases b with
        | false => exact ⟨h.1, ih h.2⟩
        | true => exact ih h.2

/-- The mask of the axes given as in the array API: `none` reduces all `ndim` axes; otherwise each
axis, possibly negative, is normalized. Returns `none` if an axis is out of range or repeated. -/
@[expose] def axisMask (ndim : Nat) (axes : Option (List Int)) : Option (List Bool) :=
  match axes with
  | none => some (List.replicate ndim true)
  | some axes =>
    match axes.mapM (normalizeAxis ndim) with
    | none => none
    | some normalized =>
      if normalized.Nodup then some ((List.range ndim).map (· ∈ normalized)) else none

theorem length_axisMask {ndim : Nat} {axes : Option (List Int)} {m : List Bool}
    (h : axisMask ndim axes = some m) : m.length = ndim := by
  unfold axisMask at h
  split at h
  · cases h; simp
  · split at h
    · cases h
    · split at h
      · cases h; simp
      · cases h

/-- The strides of the kept axes. -/
@[expose] def keptStrides : List Bool → List Int → List Int
  | false :: m, c :: cs => c :: keptStrides m cs
  | true :: m, _ :: cs => keptStrides m cs
  | _, _ => []

/-- The strides of the reduced axes. -/
@[expose] def reducedStrides : List Bool → List Int → List Int
  | false :: m, _ :: cs => reducedStrides m cs
  | true :: m, c :: cs => c :: reducedStrides m cs
  | _, _ => []

theorem length_reducedStrides : {m : List Bool} → {s : Shape} → {cs : List Int} →
    m.length = s.length → cs.length = s.length →
    (reducedStrides m cs).length = (reducedShape m s).length
  | [], [], [], _, _ => rfl
  | false :: m, _ :: s, _ :: cs, hm, hc =>
    length_reducedStrides (m := m) (s := s) (cs := cs) (by simpa using hm) (by simpa using hc)
  | true :: m, _ :: s, _ :: cs, hm, hc => by
    simp only [reducedStrides, reducedShape, List.length_cons]
    rw [length_reducedStrides (m := m) (s := s) (cs := cs) (by simpa using hm) (by simpa using hc)]
  | [], _ :: _, _, hm, _ => by simp at hm
  | _ :: _, [], _, hm, _ => by simp at hm
  | [], [], _ :: _, _, hc => by simp at hc
  | _ :: _, _ :: _, [], _, hc => by simp at hc

/-- The affine certificate of fibers: a multi-index made of kept coordinates `j` and reduced
coordinates `k` has the position `dot j keptStrides + dot k reducedStrides`. -/
theorem dot_interleave : {m : List Bool} → {s : Shape} → {cs : List Int} → {j k : List Nat} →
    m.length = s.length → cs.length = s.length → InBounds j (keptShape m s) →
    InBounds k (reducedShape m s) →
    dot (interleave m j k) cs = dot j (keptStrides m cs) + dot k (reducedStrides m cs)
  | [], [], [], [], [], _, _, _, _ => by simp [interleave, keptStrides, reducedStrides]
  | false :: m, _ :: s, c :: cs, x :: js, ks, hm, hc, hj, hk => by
    simp only [interleave, keptStrides, reducedStrides, dot_cons_cons]
    rw [dot_interleave (m := m) (s := s) (cs := cs) (j := js) (k := ks) (by simpa using hm)
      (by simpa using hc) hj.2 hk]
    lia
  | true :: m, _ :: s, c :: cs, js, x :: ks, hm, hc, hj, hk => by
    simp only [interleave, keptStrides, reducedStrides, dot_cons_cons]
    rw [dot_interleave (m := m) (s := s) (cs := cs) (j := js) (k := ks) (by simpa using hm)
      (by simpa using hc) hj hk.2]
    lia
  | [], _ :: _, _, _, _, hm, _, _, _ => by simp at hm
  | _ :: _, [], _, _, _, hm, _, _, _ => by simp at hm
  | [], [], _ :: _, _, _, _, hc, _, _ => by simp at hc
  | _ :: _, _ :: _, [], _, _, _, hc, _, _ => by simp at hc
  | [], [], [], _ :: _, _, _, _, hj, _ => by simp [keptShape] at hj
  | [], [], [], [], _ :: _, _, _, _, hk => by simp [reducedShape] at hk
  | false :: _, _ :: _, _ :: _, [], _, _, _, hj, _ => by simp [keptShape] at hj
  | true :: _, _ :: _, _ :: _, _, [], _, _, _, hk => by simp [reducedShape] at hk

/-! ### Kernels -/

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

/-! ### Blocks of axes

When the reduced axes are consecutive, the axes `p ≤ k < p + c`, the entries of `a` form `outer`
blocks of `n` slices of `inner` entries, where `outer`, `n` and `inner` are the numbers of entries of
the axes before, in and after the block. The fiber of the output entry `o * inner + i` is then the
entry `i` of the slices of block `o`, in order, and the reduction runs over the buffer of `a` without
building multi-indices (`Storage.reduceBlock`). -/

/-- The mask of `p + c + d` axes where the reduced axes are the `c` axes after the first `p`. -/
@[expose] def blockMask (p c d : Nat) : List Bool :=
  List.replicate p false ++ List.replicate c true ++ List.replicate d false

/-- The candidate block of reduced axes of a mask: the number `p` of kept axes before the first
reduced axis, and the number `c` of reduced axes after them. The reduced axes of `m` form a block
exactly when `m = blockMask p c (m.length - p - c)`. -/
@[expose] def maskBlock (m : List Bool) : Nat × Nat :=
  let p := (m.takeWhile (! ·)).length
  (p, ((m.drop p).takeWhile id).length)

/-- The number of entries of the axes before the block. -/
@[expose] def blockOuter (s : Shape) (p : Nat) : Nat := size (s.take p)

/-- The number of entries of the axes of the block. -/
@[expose] def blockMid (s : Shape) (p c : Nat) : Nat := size ((s.drop p).take c)

/-- The number of entries of the axes after the block. -/
@[expose] def blockInner (s : Shape) (p c : Nat) : Nat := size (s.drop (p + c))

theorem eq_append_block (s : Shape) (p c : Nat) :
    s = s.take p ++ (s.drop p).take c ++ s.drop (p + c) := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

theorem size_eq_block (s : Shape) (p c : Nat) :
    size s = blockOuter s p * blockMid s p c * blockInner s p c := by
  conv => lhs; rw [eq_append_block s p c]
  rw [size_append, size_append]
  rfl

theorem blockMask_succ_left (p c d : Nat) : blockMask (p + 1) c d = false :: blockMask p c d := by
  simp [blockMask, List.replicate_succ]

theorem blockMask_zero_succ (c d : Nat) : blockMask 0 (c + 1) d = true :: blockMask 0 c d := by
  simp [blockMask, List.replicate_succ]

theorem blockMask_zero_zero (d : Nat) : blockMask 0 0 d = List.replicate d false := by
  simp [blockMask]

@[simp] theorem length_blockMask (p c d : Nat) : (blockMask p c d).length = p + c + d := by
  simp [blockMask, Nat.add_assoc]

theorem le_length_of_eq_blockMask {m : List Bool} {p c : Nat}
    (hb : m = blockMask p c (m.length - p - c)) : p + c ≤ m.length := by
  have := congrArg List.length hb
  rw [length_blockMask] at this
  lia

theorem keptShape_replicate_false : ∀ {d : Nat} {s : Shape}, d = s.length →
    keptShape (List.replicate d false) s = s
  | 0, [], _ => rfl
  | d + 1, n :: s, h => by
    rw [List.replicate_succ, keptShape, keptShape_replicate_false (by simpa using h)]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem keepdimsShape_replicate_false : ∀ {d : Nat} {s : Shape}, d = s.length →
    keepdimsShape (List.replicate d false) s = s
  | 0, [], _ => rfl
  | d + 1, n :: s, h => by
    rw [List.replicate_succ, keepdimsShape, keepdimsShape_replicate_false (by simpa using h)]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem keptShape_blockMask : ∀ {p c d : Nat} {s : Shape}, p + c + d = s.length →
    keptShape (blockMask p c d) s = s.take p ++ s.drop (p + c)
  | 0, 0, d, s, h => by
    rw [blockMask_zero_zero, keptShape_replicate_false (by lia)]
    simp
  | 0, c + 1, d, n :: s, h => by
    rw [blockMask_zero_succ, keptShape, keptShape_blockMask (p := 0) (by simp at h; lia)]
    simp
  | p + 1, c, d, n :: s, h => by
    rw [blockMask_succ_left, keptShape, keptShape_blockMask (by simp at h; lia)]
    simp [show p + 1 + c = p + c + 1 by lia]
  | 0, _ + 1, _, [], h => by simp at h
  | _ + 1, _, _, [], h => by simp at h

theorem keepdimsShape_blockMask : ∀ {p c d : Nat} {s : Shape}, p + c + d = s.length →
    keepdimsShape (blockMask p c d) s = s.take p ++ List.replicate c 1 ++ s.drop (p + c)
  | 0, 0, d, s, h => by
    rw [blockMask_zero_zero, keepdimsShape_replicate_false (by lia)]
    simp
  | 0, c + 1, d, n :: s, h => by
    rw [blockMask_zero_succ, keepdimsShape, keepdimsShape_blockMask (p := 0) (by simp at h; lia)]
    simp [List.replicate_succ]
  | p + 1, c, d, n :: s, h => by
    rw [blockMask_succ_left, keepdimsShape, keepdimsShape_blockMask (by simp at h; lia)]
    simp [show p + 1 + c = p + c + 1 by lia]
  | 0, _ + 1, _, [], h => by simp at h
  | _ + 1, _, _, [], h => by simp at h

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The fiber of `a` over the kept coordinates `j`: the entries of `a` whose kept coordinates are
`j`, indexed by their reduced coordinates. -/
@[specialize] def fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) : NDArray α :=
  a.gatherCert (reducedShape m a.shape) (interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    (dot j (keptStrides m (cstrides a.shape))) (reducedStrides m (cstrides a.shape))
    (length_reducedStrides hm (length_cstrides _)) fun _ hk => by
      rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

/-- The shape of a reduction along the mask `m`. -/
@[expose] def reduceShape (m : List Bool) (s : Shape) (keepdims : Bool) : Shape :=
  if keepdims then keepdimsShape m s else keptShape m s

/-- The kept coordinates of a multi-index of the shape of a reduction. -/
@[expose] def reduceKept (m : List Bool) (keepdims : Bool) (j : List Nat) : List Nat :=
  if keepdims then dropMasked m j else j

theorem inBounds_reduceKept {m : List Bool} {s : Shape} {keepdims : Bool} {j : List Nat}
    (hj : InBounds j (reduceShape m s keepdims)) : InBounds (reduceKept m keepdims j) (keptShape m s) := by
  unfold reduceShape at hj
  unfold reduceKept
  split
  · rename_i h; simp only [h, ite_true] at hj; exact inBounds_dropMasked hj
  · rename_i h; simpa [h] using hj

/-- Reduces the axes of `a` where the mask `m` is `true`: the entry at `j` is `φ` of the fiber of
`j`. With `keepdims`, the reduced axes stay, with length `1`. -/
@[specialize] def reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then
    -- Fast path: when all axes are reduced, the only fiber is `a` itself.
    scalar (φ a)
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj))

/-- The array API's reductions: reduces with `φ` the axes `axis` (all of them if `none`), with
`keepdims`. Panics if an axis is out of range or repeated. -/
@[specialize] def reduceAxes (φ : NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduce φ m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

theorem fiber_affineValid (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) :
    AffineValid a (reducedShape m a.shape) (dot j (keptStrides m (cstrides a.shape)))
      (reducedStrides m (cstrides a.shape)) :=
  affineValid_of_cert a (g := interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    fun _ hk => by rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

theorem size_reduceShape_block {m : List Bool} {s : Shape} {p c : Nat} (hm : m.length = s.length)
    (hb : m = blockMask p c (m.length - p - c)) (keepdims : Bool) :
    Shape.size (reduceShape m s keepdims) = blockOuter s p * blockInner s p c := by
  have hl := le_length_of_eq_blockMask hb
  rw [hb]
  unfold reduceShape
  split
  · rw [keepdimsShape_blockMask (by lia), size_append, size_append, size_replicate_one,
      Nat.mul_one]
    rfl
  · rw [keptShape_blockMask (by lia), size_append]
    rfl

theorem Storage.size_reduceBlock {α : Type u} {β : Type v} [Storage α] [Storage β]
    (outer n inner r0 cnt : Nat) (op : (q : Nat) → q < outer * inner → β → α → β)
    (b : Storage.Buf α) (hr : r0 + cnt ≤ n) (hb : outer * n * inner ≤ Storage.size b)
    (out : Storage.Buf β) (hout : Storage.size out = outer * inner) :
    Storage.size (Storage.reduceBlock outer n inner r0 cnt op b hr hb out hout) = outer * inner := by
  unfold Storage.reduceBlock
  split
  · exact Subtype.property (p := fun c => Storage.size c = outer * inner) _
  · exact Subtype.property (p := fun c => Storage.size c = outer * inner) _

/-- A reduction of `a` along the block of axes `p ≤ k < p + c` (`hb`), computed in place in `out`
with `Storage.reduceBlock`: the entry at position `q` of the result is the fold of `op q`, from
`out[q]`, over the entries `r0, …, r0 + cnt - 1` of the fiber of the entry
(`getElem_reduceBlockWith`). -/
@[specialize] def reduceBlockWith (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (r0 cnt : Nat)
    (hr : r0 + cnt ≤ blockMid a.shape p c) (out : Storage.Buf β)
    (hout : Storage.size out = blockOuter a.shape p * blockInner a.shape p c)
    (op : (q : Nat) → q < blockOuter a.shape p * blockInner a.shape p c → β → α → β) :
    NDArray β where
  shape := reduceShape m a.shape keepdims
  buf := Storage.reduceBlock (blockOuter a.shape p) (blockMid a.shape p c) (blockInner a.shape p c)
    r0 cnt op a.buf hr (by rw [a.size_buf, ← size_eq_block]; exact Nat.le_refl _) out hout
  size_buf := by
    rw [Storage.size_reduceBlock, size_reduceShape_block hm hb]

/-- The first slice of every block of `a` along the axes `p ≤ k < p + c`: the starting points of
the reductions without initial value. -/
@[inline] def firstSlices (a : NDArray α) (p c : Nat) (hn : 0 < blockMid a.shape p c) :
    Storage.Buf α :=
  Storage.ofFn2 (blockOuter a.shape p) (blockInner a.shape p c)
    (fun o ho => (⟨o * blockMid a.shape p c * blockInner a.shape p c, by
      have := Nat.mul_add_mul_add_le_mul_mul (inner := blockInner a.shape p c) ho hn
      rw [a.size_buf, size_eq_block]
      simpa [Nat.add_zero] using this⟩ :
        {x : Nat // x + blockInner a.shape p c ≤ Storage.size a.buf}))
    fun x i hi => Storage.get a.buf (x.1 + i) (by have := x.2; lia)

theorem size_firstSlices (a : NDArray α) (p c : Nat) (hn : 0 < blockMid a.shape p c) :
    Storage.size (a.firstSlices p c hn) = blockOuter a.shape p * blockInner a.shape p c := by
  simp [firstSlices, Storage.size_eq]

/-- `reduce` with a left fold of `op` from `init` over each fiber, computed without building the
fibers (`reduceFold_eq`). When the reduced axes are consecutive, the buffer of `a` is read in order
(`reduceBlockWith`). -/
@[specialize] def reduceFold (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then scalar (a.foldl op init)
  else
    let pc := maskBlock m
    if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
      a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 (blockMid a.shape pc.1 pc.2) (by lia)
        (Storage.ofFn _ fun _ => init) (Storage.size_ofFn _ _) fun _ _ acc x => op acc x
    else
      ofFn (reduceShape m a.shape keepdims) fun j hj =>
        a.foldAffine (reducedShape m a.shape)
          (dot (reduceKept m keepdims j) (keptStrides m (cstrides a.shape)))
          (reducedStrides m (cstrides a.shape)) (length_reducedStrides hm (length_cstrides _))
          (fiber_affineValid a m hm _ (inBounds_reduceKept hj)) op init

/-- `reduce` with `foldFirst f init` on each fiber: each fiber is folded with `f` from its first
entry, or is `init` if it is empty (`reduceFoldFirst_eq`). When the reduced axes are consecutive,
the fibers are not built and the buffer of `a` is read in order (`reduceBlockWith`). -/
@[specialize] def reduceFoldFirst (f : α → α → α) (init : α) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray α :=
  if m.all id && !keepdims then scalar (a.foldFirst f init)
  else
    let pc := maskBlock m
    if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
      if hn : 0 < blockMid a.shape pc.1 pc.2 then
        a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 1 (blockMid a.shape pc.1 pc.2 - 1) (by lia)
          (a.firstSlices pc.1 pc.2 hn) (size_firstSlices a _ _ hn) fun _ _ acc x => f acc x
      else
        a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 0 (by lia)
          (Storage.ofFn _ fun _ => init) (Storage.size_ofFn _ _) fun _ _ acc x => f acc x
    else a.reduce (·.foldFirst f init) m hm keepdims

/-- `reduceAxes` with a left fold of `op` from `init`, computed without building the fibers. -/
@[specialize] def reduceAxesFold (op : β → α → β) (init : β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceFold op init m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- Reduces with `φ m` the axes `axis` (all of them if `none`), where `m` is the mask of the axes:
`reduceAxes` with a function of the fiber that depends on the reduced axes. Panics if an axis is
out of range or repeated. -/
@[specialize] def reduceAxesMask (φ : List Bool → NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduce (φ m) m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The sum of the entries along the axes `axis` (all of them if `none`), in NumPy's order: the entry
at `j` is `sumRuns L L` of the entries of the fiber of `j` (`getElem_sum`), where
`L = runLength m a.shape`. The runs of `L` consecutive entries of the fiber, along the last reduced
axes, are summed pairwise (`pairwiseSum`) and their sums added in order to `0`; when the last axis of
length other than `1` is kept (`L = 1`), the entries are added one by one, in row-major order. As in
NumPy, the sum of `[-0.0]` is `0.0`. For an associative and commutative addition, it is the sum of
the entries in any order (`sum_eq_reduceAxes_foldl`). Panics if an axis is out of range or repeated.

This is the specification: the code is `sumImpl` (`sum_eq_sumImpl`). -/
noncomputable def sum [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  a.reduceAxesMask (fun m x => sumRuns (runLength m a.shape) (runLength m a.shape) x.toList) axis
    keepdims

/-- `sum`, or `none` if an axis is out of range or repeated. The code is `sumImpl?`
(`sum?_eq_sumImpl?`). -/
noncomputable def sum? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  match axisMask a.ndim axis with
  | some _ => some (a.sum axis keepdims)
  | none => none

/-- The product of the entries along the axes `axis` (all of them if `none`): each fiber is
multiplied from `1`, in row-major order (`prod_eq_reduceAxes`). -/
@[specialize] def prod [Mul α] [One α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxesFold (· * ·) 1 axis keepdims

/-! ### Sums and products in another type

NumPy's `sum` and `prod` take a `dtype` argument: the type of the result, in which the entries are
accumulated. Each entry is converted to it, then added (multiplied) to the running value. By
default NumPy accumulates booleans and the signed integer types of at most 32 bits in `int64`, and
the unsigned ones in `uint64`, so that their sums do not wrap around as quickly (`Numeric.AnyReduce`).
`sumMap f` sums the entries converted by `f` as NumPy does with a cast: NumPy converts them in a
buffer of `bufferSize` entries, so that the runs are summed pairwise in pieces of `bufferSize`
entries. It is `(a.map f).sum` when the runs are shorter (`sumMap_eq_sum_map`), and is computed by
the same kernels without building `a.map f`. -/

/-- `reduceFold` along the axes `axis` (all of them if `none`) of the entries converted by `f`: each
fiber is folded with `op` from `init`, each entry being converted by `f` before it is combined. Returns
`none` if an axis is out of range or repeated. -/
@[specialize] def reduceAxesFoldMap? (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.reduceFold (fun acc x => op acc (f x)) init m (length_axisMask h) keepdims)
  | none => none

/-- The sum of the entries converted by `f`, along the axes `axis` (all of them if `none`), in
NumPy's order with a cast: as `sum`, but NumPy converts the entries in a buffer of `bufferSize`
entries, so that each run of `L = runLength m a.shape` entries is cut into pieces of
`bufferSize` entries, summed pairwise: the entry at `j` is `sumRuns L bufferSize` of the
converted entries of the fiber of `j` (`getElem_sumMap`). It is `(a.map f).sum` when the runs have
at most `bufferSize` entries (`sumMap_eq_sum_map`). This is NumPy's `sum` with a `dtype` other than
that of `a`, where `f` is the cast to the `dtype`. Panics if an axis is out of range or repeated.

This is the specification: the code is `sumMapImpl` (`sumMap_eq_sumMapImpl`). -/
noncomputable def sumMap [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.reduceAxesMask (fun m x => sumRuns (runLength m a.shape) bufferSize (x.toList.map f)) axis
    keepdims

/-- `sumMap`, or `none` if an axis is out of range or repeated. The code is `sumMapImpl?`
(`sumMap?_eq_sumMapImpl?`). -/
noncomputable def sumMap? [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match axisMask a.ndim axis with
  | some _ => some (a.sumMap f axis keepdims)
  | none => none

/-- The product of the entries converted by `f`, along the axes `axis` (all of them if `none`):
each fiber is multiplied from `1`, in row-major order, after converting each entry by `f`
(`prodMap_eq_prod_map`, `prodMap_eq_reduceAxes`). This is NumPy's `prod` with `dtype`, where `f`
is the cast to the `dtype`. Panics if an axis is out of range or repeated. -/
@[specialize] def prodMap [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.reduceAxesFold (fun acc x => acc * f x) 1 axis keepdims

/-- `prodMap`, or `none` if an axis is out of range or repeated. -/
@[specialize] def prodMap? [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.reduceAxesFoldMap? (· * ·) 1 f axis keepdims

/-- Whether all entries along the axes `axis` (all of them if `none`) are true: each fiber is
folded with `&&` from `true` (`all_eq_reduceAxes`). -/
def all (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxesFold (· && ·) true axis keepdims

/-- Whether some entry along the axes `axis` (all of them if `none`) is true: each fiber is folded
with `||` from `false` (`any_eq_reduceAxes`). -/
def any (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxesFold (· || ·) false axis keepdims

/-! ### Computation of the sums

`sum` and `sumMap` are specifications. Their code, `sumImpl` and `sumMapImpl`, is registered by the
`@[csimp]` theorems `sum_eq_sumImpl` and `sumMap_eq_sumMapImpl` of `Numeric.Spec.NDArray.Reduce`.
Both reduce with `reduceRuns`, which does not build the fibers when the reduced axes are
consecutive. -/

/-- The reduction of `a` along the block of axes `p ≤ k < p + c`, followed by axes of length `1`
only (`blockInner = 1`): the fiber of the output entry `o` is the contiguous range of the entries
`o * n, …, o * n + n - 1` of `a`, where `n = blockMid a.shape p c`, summed by
`Storage.sumRunsRange` after converting its entries by `f`. -/
@[specialize] def reduceRunsBlock [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (B : Option Nat)
    (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) (p c : Nat)
    (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1) : NDArray β where
  shape := reduceShape m a.shape keepdims
  buf := Storage.ofFn (blockOuter a.shape p) fun o =>
    Storage.sumRunsRange (blockMid a.shape p c) (B.getD (blockMid a.shape p c)) f a.buf
      (o * blockMid a.shape p c) (blockMid a.shape p c) (by
        have := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape p c) o.2
        rw [a.size_buf, size_eq_block a.shape p c, h1, Nat.mul_one]
        exact this)
  size_buf := by
    rw [Storage.size_ofFn, size_reduceShape_block hm hb keepdims, h1, Nat.mul_one]

/-- `reduce` with `sumRuns L (B.getD L)` of the entries of each fiber converted by `f`, where
`L = runLength m a.shape` (`reduceRuns_eq`): `B` is the size of NumPy's buffer, `none` without a
cast. When the reduced axes are consecutive, the fibers are not built: followed by axes of length
`1` only, each fiber is a contiguous range of the buffer of `a` (`reduceRunsBlock`); followed by
other axes, `L = 1` and the slices are added one by one to the output (`reduceBlockWith`).
Otherwise each fiber is gathered, then summed by `Storage.sumRunsRange`. -/
@[specialize] def reduceRuns [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (B : Option Nat)
    (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) : NDArray β :=
  let pc := maskBlock m
  if hb : m = blockMask pc.1 pc.2 (m.length - pc.1 - pc.2) then
    if h1 : blockInner a.shape pc.1 pc.2 = 1 then
      a.reduceRunsBlock f B m hm keepdims pc.1 pc.2 hb h1
    else
      a.reduceBlockWith m hm keepdims pc.1 pc.2 hb 0 (blockMid a.shape pc.1 pc.2) (by lia)
        (Storage.ofFn _ fun _ => 0) (Storage.size_ofFn _ _) fun _ _ acc x => acc + f x
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      Storage.sumRunsRange (runLength m a.shape) (B.getD (runLength m a.shape)) f
        (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).buf 0
        (Storage.size (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).buf)
        (by lia)

/-- The code of `sum` (`sum_eq_sumImpl`). -/
@[specialize] def sumImpl [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray α :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceRuns id none m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- The code of `sum?` (`sum?_eq_sumImpl?`). -/
@[specialize] def sumImpl? [Add α] [Zero α] [PairwiseSumOps α] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray α) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.reduceRuns id none m (length_axisMask h) keepdims)
  | none => none

/-- The code of `sumMap?` (`sumMap?_eq_sumMapImpl?`). -/
@[specialize] def sumMapImpl? [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  match h : axisMask a.ndim axis with
  | some m => some (a.reduceRuns f (some bufferSize) m (length_axisMask h) keepdims)
  | none => none

/-- The code of `sumMap` (`sumMap_eq_sumMapImpl`). -/
@[specialize] def sumMapImpl [Add β] [Zero β] [PairwiseSumOps β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceRuns f (some bufferSize) m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

end NDArray

end Numeric
