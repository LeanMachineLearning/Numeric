/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Storage

/-!
# Pairwise summation

NumPy adds floating-point numbers in a fixed order, which determines the rounding of the result. Its
sums (`np.add.reduce`, and so `np.sum`, `np.mean`, …) sum the runs of consecutive entries along
their inner loop pairwise (`pairwise_sum` in NumPy's `numpy/_core/src/umath/loops_utils.h.src`),
and add the sums of the runs in order to `0` (`sumRuns`). `python/PAIRWISE.md` describes the
algorithm, and `python/test_pairwise_model.py` checks a model of it bit for bit against NumPy.

## Specification

* `pairwiseSum w start l` is NumPy's pairwise sum of the list `l` with `w` accumulators: a run of
  fewer than `w` entries is added in order to `start`; a run of at most `16 * w` entries is a block,
  summed by `w` accumulators (`blockSum`); a longer run is split near its middle, at a multiple of
  `w`, and the sums of the two halves are added.
* `PairwiseSumOps α` gives NumPy's parameters for the type `α`: `start = -0.0` for floating-point
  numbers, and `w = 8` accumulators, or `4` for complex numbers (`Numeric.Complex`). The integer
  types sum from `0` with 8 accumulators (`PairwiseSumOps.ofZero`); their sums do not depend on
  the order.
* `sumRuns L B l` is NumPy's sum of the entries `l` of a fiber whose inner loop runs over `L`
  consecutive entries, with a buffer of `B` entries.

These definitions are specifications: lists, and recursions bounded by the length of the list,
that the kernel can evaluate. Their characterizing equations are in `Numeric.Properties.Pairwise`.

## Computation

`Storage.pairwiseRange f b lo n` computes `pairwiseSum` of the entries `lo, …, lo + n - 1` of the
buffer `b`, converted by `f`, without building a list: `Storage.pairwise8` (`Storage.pairwise4` for
complex numbers) recurses on `USize` positions, and sums the blocks by a loop over the rows of 8
(or 4) entries that keeps the accumulators in local variables (`Storage.block8Loop`,
`Storage.block4Loop`), reading the buffer at `USize` positions (`Storage.uget`).
`Storage.sumRunsRange` computes `sumRuns` of a range of a buffer.
-/

@[expose] public section

universe u v

namespace Numeric

/-- NumPy's parameters of the pairwise summation (`pairwiseSum`) of the entries of type `α`. -/
class PairwiseSumOps (α : Type u) where
  /-- The value from which a run of fewer than `accumulators` entries is summed: `-0.0` for
  floating-point numbers, so that the sum of `-0.0`s is `-0.0`. -/
  start : α
  /-- The number of accumulators of a block: `8`, or `4` for complex numbers, whose real and
  imaginary parts NumPy sums with 4 accumulators each. -/
  accumulators : Nat
  accumulators_pos : 0 < accumulators

/-- The parameters that sum from `0` with 8 accumulators: those of the integer types. NumPy adds
integers one by one, but their sums do not depend on the order (`pairwiseSum_eq_foldl`). -/
@[reducible] def PairwiseSumOps.ofZero (α : Type u) [Zero α] : PairwiseSumOps α := ⟨0, 8, by decide⟩

instance : PairwiseSumOps Float := ⟨-0.0, 8, by decide⟩
instance : PairwiseSumOps Float32 := ⟨-0.0, 8, by decide⟩
instance : PairwiseSumOps Nat := .ofZero Nat
instance : PairwiseSumOps Int := .ofZero Int
instance : PairwiseSumOps Int8 := .ofZero Int8
instance : PairwiseSumOps Int16 := .ofZero Int16
instance : PairwiseSumOps Int32 := .ofZero Int32
instance : PairwiseSumOps Int64 := .ofZero Int64
instance : PairwiseSumOps UInt8 := .ofZero UInt8
instance : PairwiseSumOps UInt16 := .ofZero UInt16
instance : PairwiseSumOps UInt32 := .ofZero UInt32
instance : PairwiseSumOps UInt64 := .ofZero UInt64

/-! ### Specification -/

/-- Where NumPy's pairwise summation splits a run of `n` entries, with `w` accumulators: half of
`n`, rounded down to a multiple of `w`. -/
def pairwiseSplit (w n : Nat) : Nat := w * (n / (2 * w))

theorem two_mul_pairwiseSplit_le (w n : Nat) : 2 * pairwiseSplit w n ≤ n := by
  have := Nat.div_mul_le_self n (2 * w)
  unfold pairwiseSplit
  rw [← Nat.mul_assoc, Nat.mul_comm]
  exact this

theorem pos_pairwiseSplit {w n : Nat} (hw : 0 < w) (h : 16 * w < n) : 8 ≤ pairwiseSplit w n := by
  have h1 : 8 ≤ n / (2 * w) := (Nat.le_div_iff_mul_le (by lia)).2 (by
    rw [Nat.mul_comm, Nat.mul_assoc]; lia)
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hw)

theorem pairwiseSplit_lt {w n : Nat} (hw : 0 < w) (h : 16 * w < n) : pairwiseSplit w n < n := by
  have := two_mul_pairwiseSplit_le w n
  have := pos_pairwiseSplit hw h
  lia

section Spec

variable {α : Type u} [Add α] [Zero α]

/-- Adds the entries of a list in adjacent pairs: `[x₀ + x₁, x₂ + x₃, …]`, keeping a last entry
without a partner. -/
def addPairs : List α → List α
  | x :: y :: l => (x + y) :: addPairs l
  | l => l

/-- The sum of the entries of a list as a balanced binary tree: `addPairs`, repeated until one entry
is left; `0` for the empty list. For 8 entries: `((x₀ + x₁) + (x₂ + x₃)) + ((x₄ + x₅) + (x₆ + x₇))`.
The `l.length` repetitions are more than enough: a single entry is left after `⌈log₂ n⌉` of
them, and `addPairs` keeps it. -/
def treeSum (l : List α) : α := (Nat.repeat addPairs l.length l).headD 0

/-- Adds `t` rows of `w` entries of `l`, in order, to the accumulators `acc`, entrywise: the
accumulator `j` gets the entries `j`, `w + j`, …, `(t - 1) * w + j` of `l`. -/
def addRows (w : Nat) : Nat → List α → List α → List α
  | 0, acc, _ => acc
  | t + 1, acc, l => addRows w t (List.zipWith (· + ·) acc (l.take w)) (l.drop w)

/-- NumPy's sum of a block of `n` entries with `w` accumulators, for `w ≤ n ≤ 16 * w`: the
accumulators start from the first `w` entries; the next rows of `w` entries are added to them,
entrywise, up to the entry `n - n % w` (`addRows`); the accumulators are added as a balanced tree
(`treeSum`); the last `n % w` entries are added in order to the result. -/
def blockSum (w : Nat) (l : List α) : α :=
  (l.drop (l.length / w * w)).foldl (· + ·)
    (treeSum (addRows w (l.length / w - 1) (l.take w) (l.drop w)))

/-- `pairwiseSum`, with a recursion depth bounded by `fuel`. -/
def pairwiseSumAux (w : Nat) (start : α) : Nat → List α → α
  | 0, l => l.foldl (· + ·) start
  | fuel + 1, l =>
    if l.length < w then l.foldl (· + ·) start
    else if l.length ≤ 16 * w then blockSum w l
    else
      pairwiseSumAux w start fuel (l.take (pairwiseSplit w l.length)) +
        pairwiseSumAux w start fuel (l.drop (pairwiseSplit w l.length))

/-- NumPy's pairwise sum of the entries of `l`, with `w` accumulators (`pairwise_sum` in NumPy's
`loops_utils.h.src`). With `n = l.length`:
* `n < w`: the entries are added in order to `start` (`pairwiseSum_of_lt`);
* `w ≤ n ≤ 16 * w`: `blockSum w l` (`pairwiseSum_of_le`);
* `16 * w < n`: the sums of the first `pairwiseSplit w n` entries and of the others, added
  (`pairwiseSum_of_gt`).

The recursion depth is bounded by `n`, which is enough: each half is shorter than `l`. -/
def pairwiseSum (w : Nat) (start : α) (l : List α) : α :=
  pairwiseSumAux w start l.length l

/-- `chunks`, with at most `fuel + 1` pieces. -/
def chunksAux (n : Nat) : Nat → List α → List (List α)
  | _, [] => []
  | 0, l => [l]
  | fuel + 1, l => l.take n :: chunksAux n fuel (l.drop n)

/-- The consecutive pieces of `n` entries of `l`, the last one possibly shorter; for `0 < n`,
there are `⌈l.length / n⌉` of them (`chunks_eq_map_range`). -/
def chunks (n : Nat) (l : List α) : List (List α) := chunksAux n l.length l

/-- NumPy's sum of the entries `l` of a fiber, in row-major order, when the inner loop of NumPy's
iterator runs over `L` consecutive entries (`runLength`) and its buffer holds `B` entries:
* `L ≤ 1`: the inner loop runs along a kept axis and adds the entries one by one to the output
  entries: the left fold from `0`;
* otherwise the runs of `L` entries are cut into pieces of `B` entries, each summed pairwise
  (`pairwiseSum`), and the sums of the pieces are added in order to `0`.

NumPy buffers the entries when it casts them (`sum` with a `dtype`), with `B = 8192`; otherwise
each run is a single piece, which `B = L` expresses. -/
def sumRuns [PairwiseSumOps α] (L B : Nat) (l : List α) : α :=
  if L ≤ 1 then l.foldl (· + ·) 0
  else ((chunks L l).flatMap (chunks B)).foldl
    (fun acc p => acc + pairwiseSum (PairwiseSumOps.accumulators α) PairwiseSumOps.start p) 0

/-- The size of NumPy's buffer (`np.getbufsize()`), in entries: the length of the pieces of the
sums with a cast (`sumRuns`). -/
def bufferSize : Nat := 8192

end Spec

end Numeric

end

/-! ### Computation

The kernels are not exposed: other modules use their theorems (`Numeric.Properties.Pairwise`). -/

public section

universe u v

namespace Numeric.Storage

variable {α : Type u} {β : Type v} [Storage α] [Add β] [Zero β]

/-- The entries `lo, …, lo + n - 1` of `b`, converted by `f`: the list that the kernels sum. The
fallbacks of the kernels for buffers of `USize.size` entries or more sum it with the
specification. -/
def rangeList (f : α → β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) : List β :=
  List.ofFn fun i : Fin n => f (get b (lo + i) (by lia))

/-- Adds `f` of the entries `lo, …, lo + n - 1` of `b`, in order, to `init`. -/
@[inline] def addRange (f : α → β) (init : β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) : β :=
  ufold n (fun i _ acc => acc + f (get b (lo + i) (by lia))) init

/-- The loop of `block8`, with `USize` counters: adds the rows of 8 entries of `b` at the
positions `p, p + 8, …`, `iEnd - i` of them, entrywise to the accumulators `r₀, …, r₇` (after
converting them by `f`), then adds the accumulators as `((r₀ + r₁) + (r₂ + r₃)) + ((r₄ + r₅) +
(r₆ + r₇))` (`block8Loop_eq`). -/
@[specialize] def block8Loop (f : α → β) (b : Buf α) (hb : size b < USize.size) (iEnd i p : USize)
    (hp : p.toNat + 8 * (iEnd.toNat - i.toNat) ≤ size b) (r₀ r₁ r₂ r₃ r₄ r₅ r₆ r₇ : β) : β :=
  if h : i < iEnd then
    have hi : i.toNat < iEnd.toNat := USize.lt_iff_toNat_lt.1 h
    have hpi : p.toNat + 8 ≤ size b := by lia
    block8Loop f b hb iEnd (i + 1) (p + 8) (by
        rw [USize.toNat_add_one_of_lt (by have := iEnd.toNat_lt_size; lia),
          USize.toNat_add_ofNat_of_lt (by lia)]
        lia)
      (r₀ + f (uget b p (by lia)))
      (r₁ + f (uget b (p + 1) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₂ + f (uget b (p + 2) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₃ + f (uget b (p + 3) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₄ + f (uget b (p + 4) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₅ + f (uget b (p + 5) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₆ + f (uget b (p + 6) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₇ + f (uget b (p + 7) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
  else ((r₀ + r₁) + (r₂ + r₃)) + ((r₄ + r₅) + (r₆ + r₇))
termination_by iEnd.toNat - i.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by have := iEnd.toNat_lt_size; lia)]
  lia

/-- The loop of `block4`, with `USize` counters: as `block8Loop`, with 4 accumulators, added as
`(r₀ + r₁) + (r₂ + r₃)` (`block4Loop_eq`). -/
@[specialize] def block4Loop (f : α → β) (b : Buf α) (hb : size b < USize.size) (iEnd i p : USize)
    (hp : p.toNat + 4 * (iEnd.toNat - i.toNat) ≤ size b) (r₀ r₁ r₂ r₃ : β) : β :=
  if h : i < iEnd then
    have hi : i.toNat < iEnd.toNat := USize.lt_iff_toNat_lt.1 h
    have hpi : p.toNat + 4 ≤ size b := by lia
    block4Loop f b hb iEnd (i + 1) (p + 4) (by
        rw [USize.toNat_add_one_of_lt (by have := iEnd.toNat_lt_size; lia),
          USize.toNat_add_ofNat_of_lt (by lia)]
        lia)
      (r₀ + f (uget b p (by lia)))
      (r₁ + f (uget b (p + 1) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₂ + f (uget b (p + 2) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (r₃ + f (uget b (p + 3) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
  else (r₀ + r₁) + (r₂ + r₃)
termination_by iEnd.toNat - i.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by have := iEnd.toNat_lt_size; lia)]
  lia

/-- Adds `f` of the entries `p, …, pEnd - 1` of `b`, in order, to `acc`, with a `USize` counter
(`addRangeU_eq`). -/
@[specialize] def addRangeU (f : α → β) (b : Buf α) (pEnd : USize) (hEnd : pEnd.toNat ≤ size b)
    (p : USize) (acc : β) : β :=
  if h : p < pEnd then
    have : p.toNat < pEnd.toNat := USize.lt_iff_toNat_lt.1 h
    addRangeU f b pEnd hEnd (p + 1) (acc + f (uget b p (by lia)))
  else acc
termination_by pEnd.toNat - p.toNat
decreasing_by
  rw [USize.toNat_add_one_of_lt (by have := pEnd.toNat_lt_size; lia)]
  lia

/-- `blockSum 8` of the entries `lo, …, lo + n - 1` of `b`, converted by `f`, for `8 ≤ n`, with
`USize` positions: the accumulators are local variables of `block8Loop` (`block8_eq`). -/
@[inline] def block8 (f : α → β) (b : Buf α) (hb : size b < USize.size) (lo n : USize)
    (h : lo.toNat + n.toNat ≤ size b) (hn : 8 ≤ n.toNat) : β :=
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  have hd : (n / 8).toNat = n.toNat / 8 := by rw [USize.toNat_div, h8]
  have hd1 : (n / 8 - 1).toNat = n.toNat / 8 - 1 := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hd, USize.toNat_one]; lia), hd,
      USize.toNat_one]
  have hm : (n / 8 * 8).toNat = n.toNat / 8 * 8 := by
    rw [USize.toNat_mul, hd, h8, Nat.mod_eq_of_lt (by
      have := Nat.div_mul_le_self n.toNat 8; have := n.toNat_lt_size
      rw [show 2 ^ System.Platform.numBits = USize.size from rfl]; lia)]
  have := Nat.div_mul_le_self n.toNat 8
  addRangeU f b (lo + n) (by rw [USize.toNat_add_of_le h hb]; exact h) (lo + n / 8 * 8)
    (block8Loop f b hb (n / 8 - 1) 0 (lo + 8) (by
        rw [hd1, USize.toNat_zero, USize.toNat_add_ofNat_of_lt (by lia)]
        lia)
      (f (uget b lo (by lia)))
      (f (uget b (lo + 1) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 2) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 3) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 4) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 5) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 6) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 7) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia))))

/-- `blockSum 4` of the entries `lo, …, lo + n - 1` of `b`, converted by `f`, for `4 ≤ n`, with
`USize` positions: the accumulators are local variables of `block4Loop` (`block4_eq`). -/
@[inline] def block4 (f : α → β) (b : Buf α) (hb : size b < USize.size) (lo n : USize)
    (h : lo.toNat + n.toNat ≤ size b) (hn : 4 ≤ n.toNat) : β :=
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  have hd : (n / 4).toNat = n.toNat / 4 := by rw [USize.toNat_div, h4]
  have hd1 : (n / 4 - 1).toNat = n.toNat / 4 - 1 := by
    rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hd, USize.toNat_one]; lia), hd,
      USize.toNat_one]
  have hm : (n / 4 * 4).toNat = n.toNat / 4 * 4 := by
    rw [USize.toNat_mul, hd, h4, Nat.mod_eq_of_lt (by
      have := Nat.div_mul_le_self n.toNat 4; have := n.toNat_lt_size
      rw [show 2 ^ System.Platform.numBits = USize.size from rfl]; lia)]
  have := Nat.div_mul_le_self n.toNat 4
  addRangeU f b (lo + n) (by rw [USize.toNat_add_of_le h hb]; exact h) (lo + n / 4 * 4)
    (block4Loop f b hb (n / 4 - 1) 0 (lo + 4) (by
        rw [hd1, USize.toNat_zero, USize.toNat_add_ofNat_of_lt (by lia)]
        lia)
      (f (uget b lo (by lia)))
      (f (uget b (lo + 1) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 2) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia)))
      (f (uget b (lo + 3) (by rw [USize.toNat_add_ofNat_of_lt (by lia)]; lia))))

theorem toNat_mul_div_eq_pairwiseSplit {n : USize} {w w₂ : Nat} (hw : w < 2 ^ 16) (hw₂ : w₂ = 2 * w) :
    ((OfNat.ofNat w : USize) * (n / OfNat.ofNat w₂)).toNat = pairwiseSplit w n.toNat := by
  subst hw₂
  have h1 : (OfNat.ofNat w : USize).toNat = w := USize.toNat_ofNat_of_lt_two_pow (by lia)
  have h2 : (OfNat.ofNat (2 * w) : USize).toNat = 2 * w := USize.toNat_ofNat_of_lt_two_pow (by lia)
  have := two_mul_pairwiseSplit_le w n.toNat
  have := n.toNat_lt_size
  rw [USize.toNat_mul, USize.toNat_div, h1, h2, Nat.mod_eq_of_lt (by
    rw [show 2 ^ System.Platform.numBits = USize.size from rfl]; unfold pairwiseSplit at *; lia)]
  rfl

/-- `pairwiseSum 8 start` of the entries `lo, …, lo + n - 1` of `b`, converted by `f`, with `USize`
positions and lengths (`pairwise8_eq`). -/
@[specialize] def pairwise8 (f : α → β) (start : β) (b : Buf α) (hb : size b < USize.size)
    (lo n : USize) (h : lo.toNat + n.toNat ≤ size b) : β :=
  have h8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  have h128 : (128 : USize).toNat = 128 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  if hlt : n < 8 then
    addRangeU f b (lo + n) (by rw [USize.toNat_add_of_le h hb]; exact h) lo start
  else if hle : n ≤ 128 then
    block8 f b hb lo n h (by rw [USize.lt_iff_toNat_lt, h8] at hlt; lia)
  else
    have hk := toNat_mul_div_eq_pairwiseSplit (n := n) (w := 8) (w₂ := 16) (by decide) rfl
    have hgt : 16 * 8 < n.toNat := by rw [USize.le_iff_toNat_le, h128] at hle; lia
    have := pairwiseSplit_lt (by decide) hgt
    have hsub : (n - 8 * (n / 16)).toNat = n.toNat - pairwiseSplit 8 n.toNat := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hk]; lia), hk]
    pairwise8 f start b hb lo (8 * (n / 16)) (by rw [hk]; lia) +
      pairwise8 f start b hb (lo + 8 * (n / 16)) (n - 8 * (n / 16)) (by
        rw [hsub, USize.toNat_add_of_le (N := size b) (by rw [hk]; lia) hb, hk]; lia)
termination_by n.toNat
decreasing_by
  all_goals
    have hk := toNat_mul_div_eq_pairwiseSplit (n := n) (w := 8) (w₂ := 16) (by decide) rfl
    have h128 : (128 : USize).toNat = 128 := USize.toNat_ofNat_of_lt_two_pow (by decide)
    have hgt : 16 * 8 < n.toNat := by rw [USize.le_iff_toNat_le, h128] at hle; lia
    have := pairwiseSplit_lt (by decide) hgt
    have := pos_pairwiseSplit (by decide) hgt
    first
    | rw [hk]; lia
    | rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hk]; lia), hk]; lia

/-- `pairwiseSum 4 start` of the entries `lo, …, lo + n - 1` of `b`, converted by `f`, with `USize`
positions and lengths (`pairwise4_eq`). -/
@[specialize] def pairwise4 (f : α → β) (start : β) (b : Buf α) (hb : size b < USize.size)
    (lo n : USize) (h : lo.toNat + n.toNat ≤ size b) : β :=
  have h4 : (4 : USize).toNat = 4 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  have h64 : (64 : USize).toNat = 64 := USize.toNat_ofNat_of_lt_two_pow (by decide)
  if hlt : n < 4 then
    addRangeU f b (lo + n) (by rw [USize.toNat_add_of_le h hb]; exact h) lo start
  else if hle : n ≤ 64 then
    block4 f b hb lo n h (by rw [USize.lt_iff_toNat_lt, h4] at hlt; lia)
  else
    have hk := toNat_mul_div_eq_pairwiseSplit (n := n) (w := 4) (w₂ := 8) (by decide) rfl
    have hgt : 16 * 4 < n.toNat := by rw [USize.le_iff_toNat_le, h64] at hle; lia
    have := pairwiseSplit_lt (by decide) hgt
    have hsub : (n - 4 * (n / 8)).toNat = n.toNat - pairwiseSplit 4 n.toNat := by
      rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hk]; lia), hk]
    pairwise4 f start b hb lo (4 * (n / 8)) (by rw [hk]; lia) +
      pairwise4 f start b hb (lo + 4 * (n / 8)) (n - 4 * (n / 8)) (by
        rw [hsub, USize.toNat_add_of_le (N := size b) (by rw [hk]; lia) hb, hk]; lia)
termination_by n.toNat
decreasing_by
  all_goals
    have hk := toNat_mul_div_eq_pairwiseSplit (n := n) (w := 4) (w₂ := 8) (by decide) rfl
    have h64 : (64 : USize).toNat = 64 := USize.toNat_ofNat_of_lt_two_pow (by decide)
    have hgt : 16 * 4 < n.toNat := by rw [USize.le_iff_toNat_le, h64] at hle; lia
    have := pairwiseSplit_lt (by decide) hgt
    have := pos_pairwiseSplit (by decide) hgt
    first
    | rw [hk]; lia
    | rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le, hk]; lia), hk]; lia

variable [PairwiseSumOps β]

/-- `pairwiseSum` of the entries `lo, …, lo + n - 1` of `b`, converted by `f`, with NumPy's
parameters of `β` (`pairwiseRange_eq`): with 8 or 4 accumulators, by `pairwise8` or `pairwise4`,
which recurse on `USize` positions and keep the accumulators in local variables; with another number
of accumulators, or a buffer of `USize.size` entries or more, by the specification. -/
@[specialize] def pairwiseRange (f : α → β) (b : Buf α) (lo n : Nat) (h : lo + n ≤ size b) : β :=
  if hb : size b < USize.size then
    have e : ∀ k, k ≤ size b → k.toUSize.toNat = k := fun k hk => USize.toNat_ofNat_of_lt' (by lia)
    if PairwiseSumOps.accumulators β = 8 then
      pairwise8 f PairwiseSumOps.start b hb lo.toUSize n.toUSize (by
        rw [e lo (by lia), e n (by lia)]; exact h)
    else if PairwiseSumOps.accumulators β = 4 then
      pairwise4 f PairwiseSumOps.start b hb lo.toUSize n.toUSize (by
        rw [e lo (by lia), e n (by lia)]; exact h)
    else pairwiseSum (PairwiseSumOps.accumulators β) PairwiseSumOps.start (rangeList f b lo n h)
  else pairwiseSum (PairwiseSumOps.accumulators β) PairwiseSumOps.start (rangeList f b lo n h)

/-- Adds to `acc`, in order, the pairwise sums (`pairwiseRange`) of the pieces of `B` entries of
the run of the entries `lo, …, lo + len - 1` of `b`, converted by `f`. -/
@[specialize] def addPieces (B : Nat) (f : α → β) (b : Buf α) (lo len : Nat)
    (h : lo + len ≤ size b) (acc : β) : β :=
  ufold ((len + B - 1) / B) (fun s hs acc =>
    acc + pairwiseRange f b (lo + s * B) (min B (len - s * B)) (by
      have := Nat.mul_lt_of_lt_div_add_sub hs
      generalize s * B = y at *
      lia)) acc

/-- `sumRuns L B` of the entries `lo, …, lo + n - 1` of `b`, converted by `f`
(`sumRunsRange_eq`): the runs of `L` entries, cut into pieces of `B` entries, are summed by
`pairwiseRange`. -/
@[specialize] def sumRunsRange (L B : Nat) (f : α → β) (b : Buf α) (lo n : Nat)
    (h : lo + n ≤ size b) : β :=
  if L ≤ 1 then addRange f 0 b lo n h
  else
    ufold ((n + L - 1) / L) (fun r hr acc =>
      addPieces B f b (lo + r * L) (min L (n - r * L)) (by
        have := Nat.mul_lt_of_lt_div_add_sub hr
        generalize r * L = x at *
        lia) acc) 0

end Numeric.Storage

end
