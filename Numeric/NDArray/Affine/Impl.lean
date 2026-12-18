/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine.Defs
public import Numeric.ForLean.Fold

/-!
# The code of the affine gathers

`gatherAffineRowsImpl` and `gatherAffineImpl` compute `NDArray.gatherAffineRows` and
`NDArray.gatherAffine` (`Numeric.NDArray.Affine`, where the `@[csimp]` theorems substitute them):
row by row, the start of each row given by an odometer over the outer axes (`Storage.affineOdo`).
Rows of stride `1` are copied as contiguous blocks (`contigRow`); the other rows use one
multiplication and one addition per entry (`upRow`, `downRow`). `foldAffine` folds over the entries
of an affine gather without building it.

The file also holds the buffer kernels of the other operations that copy entries around, each
specified against `Storage.toArray`: `Storage.appendSlice` (a contiguous block), `Storage.gather3`
(a buffer read as slabs, with one block per row at a per-row offset: gathers along an axis) and
`Storage.concatRows` (the rows of several buffers side by side: concatenations and stacks).

The buffer kernels and the helpers of the rows are exposed, as all of `Numeric.NDArray.Affine` was
(other modules unfold them); the twins `gatherAffineRowsImpl` and `gatherAffineImpl`, and
`foldAffine`, are not.
-/

@[expose] public section

namespace Numeric

open Shape

namespace Storage

universe u

variable {α : Type u} [Storage α]

/-- Appends to `acc` the `len` entries of `src` from position `start` on. A single entry is pushed
directly, without entering a loop. -/
@[inline] def appendSlice (acc src : Buf α) (start len : Nat) (h : start + len ≤ size src) : Buf α :=
  if hl : len = 1 then push acc (get src start (by lia))
  else ufold len (fun l hl acc => push acc (get src (start + l) (by lia))) acc

theorem toArray_appendSlice (acc src : Buf α) (start len : Nat) (h : start + len ≤ size src) :
    toArray (appendSlice acc src start len h) = toArray acc ++
      Array.ofFn (fun l : Fin len => (toArray src)[start + l.val]'(by rw [← size_eq]; lia)) := by
  unfold appendSlice
  split
  · rename_i h1
    subst h1
    simp [Array.ofFn_succ]
  · simp only [ufold_eq_fold, get_eq']
    exact toArray_fold_push' len _ acc

/-- A fold whose steps each append `K` entries appends them all, in order. -/
theorem toArray_fold_chunks {K : Nat} : ∀ (n : Nat) (step : (q : Nat) → q < n → Buf α → Buf α)
    (A : (q : Nat) → q < n → (r : Nat) → r < K → α)
    (_ : ∀ q hq acc, toArray (step q hq acc) =
      toArray acc ++ Array.ofFn (fun r : Fin K => A q hq r.val r.isLt))
    (acc : Buf α),
    toArray (Nat.fold n step acc) = toArray acc ++ Array.ofFn (fun k : Fin (n * K) =>
      A (k / K) (Nat.div_lt_of_lt_mul' k.isLt) (k % K) (Nat.mod_lt_of_lt_mul k.isLt))
  | 0, _, _, _, acc => by simp
  | n + 1, step, A, hstep, acc => by
    have ih := toArray_fold_chunks n (fun q hq => step q (by lia)) (fun q hq => A q (by lia))
      (fun q hq acc => hstep q (by lia) acc) acc
    rw [Nat.fold_succ, hstep, ih, Array.append_assoc]
    congr 1
    apply Array.ext (by simp [Nat.succ_mul])
    intro k h₁ h₂
    simp only [Array.size_append, Array.size_ofFn] at h₁
    rw [Array.getElem_ofFn]
    by_cases hk : k < n * K
    · rw [Array.getElem_append_left (by simpa using hk), Array.getElem_ofFn]
    · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      have hpos : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h₁)
      have hq : k / K = n := by
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.succ_mul]; lia))
        · exact (Nat.le_div_iff_mul_le hpos).2 (by lia)
      have hl : k % K = k - n * K := by
        have := Nat.div_add_mod' k K
        rw [hq] at this
        lia
      simp only [Array.size_ofFn]
      exact Nat.congr_arg₂_of_lt A _ _ _ _ hq.symm hl.symm

/-- Gathers `P * (M * B)` entries of `src`: entry `(p * M + i) * B + b` is the entry of `src` at
`p * S + off i + b`. The source is read as `P` slabs of `S` entries; each output row of `B` entries
is a contiguous block of a slab, at the offset `off i`, computed once per row. -/
@[inline] def gather3 (src : Buf α) (P M B S : Nat) (hS : P * S ≤ size src)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) : Buf α :=
  ufold P (fun p hp acc =>
    let base := p * S
    ufold M (fun i hi acc =>
      appendSlice acc src (base + (off i hi).1) B (Nat.mul_add_add_le_of_mul_le hS hp (off i hi).2)) acc)
    (empty (P * (M * B)))

theorem toArray_gather3 (src : Buf α) (P M B S : Nat) (hS : P * S ≤ size src)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) :
    toArray (gather3 src P M B S hS off) = Array.ofFn (fun k : Fin (P * (M * B)) =>
      (toArray src)[k / (M * B) * S + (off (k % (M * B) / B) (Nat.div_lt_of_lt_mul'
        (Nat.mod_lt_of_lt_mul k.isLt))).1 + k % (M * B) % B]'(by
          rw [← size_eq]
          have := Nat.mul_add_add_le_of_mul_le hS (Nat.div_lt_of_lt_mul' k.isLt) (off (k % (M * B) / B) (Nat.div_lt_of_lt_mul'
            (Nat.mod_lt_of_lt_mul k.isLt))).2
          have := Nat.mod_lt_of_lt_mul (Nat.mod_lt_of_lt_mul k.isLt)
          lia)) := by
  simp only [gather3, ufold_eq_fold]
  rw [toArray_fold_chunks (K := M * B) P _ (fun p hp r hr => (toArray src)[p * S + (off (r / B)
      (Nat.div_lt_of_lt_mul' hr)).1 + r % B]'(by
        rw [← size_eq]
        have := Nat.mul_add_add_le_of_mul_le hS hp (off (r / B) (Nat.div_lt_of_lt_mul' hr)).2
        have := Nat.mod_lt_of_lt_mul hr
        lia))]
  · simp
  · intro p hp acc
    rw [toArray_fold_chunks (K := B) M _ (fun i hi b hb => (toArray src)[p * S + (off i hi).1 + b]'(by
        rw [← size_eq]
        have := Nat.mul_add_add_le_of_mul_le hS hp (off i hi).2
        lia))]
    intro i hi acc
    rw [toArray_appendSlice]

theorem size_gather3 (src : Buf α) (P M B S : Nat) (hS : P * S ≤ size src)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) :
    size (gather3 src P M B S hS off) = P * (M * B) := by
  rw [size_eq, toArray_gather3, Array.size_ofFn]

theorem getElem_toArray_gather3 (src : Buf α) (P M B S : Nat) (hS : P * S ≤ size src)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) {p i b : Nat} (hp : p < P) (hi : i < M)
    (hb : b < B) (h : (p * M + i) * B + b < (toArray (gather3 src P M B S hS off)).size) :
    (toArray (gather3 src P M B S hS off))[(p * M + i) * B + b] =
      (toArray src)[p * S + (off i hi).1 + b]'(by
        rw [← size_eq]; have := Nat.mul_add_add_le_of_mul_le hS hp (off i hi).2; lia) := by
  have e : (p * M + i) * B + b = p * (M * B) + (i * B + b) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hib : i * B + b < M * B := by
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    generalize i * B = x at *
    generalize M * B = y at *
    lia
  simp only [toArray_gather3, Array.getElem_ofFn]
  have h1 : ((p * M + i) * B + b) / (M * B) = p := by rw [e, Nat.mul_add_div_of_lt hib]
  have h2 : ((p * M + i) * B + b) % (M * B) = i * B + b := by rw [e, Nat.mul_add_mod_of_lt hib]
  have h3 : (i * B + b) / B = i := Nat.mul_add_div_of_lt hb
  have h4 : (i * B + b) % B = b := Nat.mul_add_mod_of_lt hb
  congr 1
  have h5 : off (((p * M + i) * B + b) % (M * B) / B) (Nat.div_lt_of_lt_mul'
      (Nat.mod_lt_of_lt_mul (by rw [toArray_gather3, Array.size_ofFn] at h; exact h))) = off i hi := by
    congr 1
    rw [h2, h3]
  rw [h5, h1, h2, h4]

/-- A source of `concatRows`: a buffer read as `P` rows of `len` entries. -/
structure RowSrc (α : Type u) [Storage α] (P : Nat) where
  /-- The buffer. -/
  buf : Buf α
  /-- The length of a row. -/
  len : Nat
  le : P * len ≤ size buf

theorem RowSrc.bound {P : Nat} (x : RowSrc α P) {p : Nat} (hp : p < P) :
    p * x.len + x.len ≤ size x.buf :=
  Nat.mul_add_add_le_of_mul_le (o := 0) x.le hp (by lia)

/-- Appends row `p` of each source of `srcs` to `acc`, in order. -/
@[specialize] def appendRows {P : Nat} (p : Nat) (hp : p < P) (acc : Buf α) :
    List (RowSrc α P) → Buf α
  | [] => acc
  | x :: xs => appendRows p hp (appendSlice acc x.buf (p * x.len) x.len (x.bound hp)) xs

/-- `appendRows`, with the sources in an array: one loop over their indices, which reads each
source without the reference counting of a traversal of a shared list. -/
@[specialize] def appendRowsArr {P : Nat} (p : Nat) (hp : p < P) (srcs : Array (RowSrc α P))
    (acc : Buf α) : Buf α :=
  ufold srcs.size (fun i hi acc =>
    let x := srcs[i]
    appendSlice acc x.buf (p * x.len) x.len (x.bound hp)) acc

theorem appendRows_eq_foldl {P : Nat} (p : Nat) (hp : p < P) : ∀ (acc : Buf α) (srcs : List (RowSrc α P)),
    appendRows p hp acc srcs =
      srcs.foldl (fun acc x => appendSlice acc x.buf (p * x.len) x.len (x.bound hp)) acc
  | acc, [] => rfl
  | acc, x :: xs => by rw [appendRows, appendRows_eq_foldl p hp _ xs, List.foldl_cons]

theorem appendRowsArr_toArray {P : Nat} (p : Nat) (hp : p < P) (srcs : List (RowSrc α P))
    (acc : Buf α) : appendRowsArr p hp srcs.toArray acc = appendRows p hp acc srcs := by
  rw [appendRows_eq_foldl, ← List.foldl_toArray, ← Array.fold_getElem_eq_foldl, appendRowsArr,
    ufold_eq_fold]

/-- `concatRows`, by appending all the rows to an empty buffer. The sources are read from an array
(`appendRowsArr`). -/
@[inline] def concatRowsPush (P : Nat) (srcs : List (RowSrc α P)) : Buf α :=
  let arr := srcs.toArray
  ufold P (fun p hp acc => appendRowsArr p hp arr acc) (empty (P * (srcs.map (·.len)).sum))

/-- The rows of the sources `srcs` side by side: row `p` of the result is row `p` of each source
of `srcs`, in order. Each row of a source is copied as a contiguous block. With a single row and a
first source that is a whole buffer, the result starts from that buffer (copied once, by the first
push) and only the other sources are pushed. -/
@[inline] def concatRows (P : Nat) (srcs : List (RowSrc α P)) : Buf α :=
  match srcs with
  | x :: xs => if h : P = 1 ∧ x.len = size x.buf then appendRows 0 (by lia) x.buf xs
    else concatRowsPush P (x :: xs)
  | [] => concatRowsPush P []

theorem size_appendSlice (acc src : Buf α) (start len : Nat) (h : start + len ≤ size src) :
    size (appendSlice acc src start len h) = size acc + len := by
  rw [size_eq, size_eq, toArray_appendSlice, Array.size_append, Array.size_ofFn]

theorem size_appendRows {P : Nat} (p : Nat) (hp : p < P) : ∀ (acc : Buf α) (srcs : List (RowSrc α P)),
    size (appendRows p hp acc srcs) = size acc + (srcs.map (·.len)).sum
  | acc, [] => by simp [appendRows]
  | acc, x :: xs => by
    rw [appendRows, size_appendRows, size_appendSlice, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem size_concatRowsPush (P : Nat) (srcs : List (RowSrc α P)) :
    size (concatRowsPush P srcs) = P * (srcs.map (·.len)).sum := by
  have key : ∀ (n : Nat) (hn : n ≤ P), size (Nat.fold n (fun p hp acc => appendRows p (by lia) acc srcs)
      (empty (P * (srcs.map (·.len)).sum) : Buf α)) = n * (srcs.map (·.len)).sum := by
    intro n
    induction n with
    | zero => intro; simp [size_eq]
    | succ n ih =>
      intro hn
      rw [Nat.fold_succ, size_appendRows, ih (by lia), Nat.succ_mul]
  simp only [concatRowsPush, ufold_eq_fold, appendRowsArr_toArray]
  exact key P (Nat.le_refl _)

theorem size_concatRows (P : Nat) (srcs : List (RowSrc α P)) :
    size (concatRows P srcs) = P * (srcs.map (·.len)).sum := by
  unfold concatRows
  split
  · split
    · rename_i x xs h
      rw [size_appendRows, List.map_cons, List.sum_cons, ← h.2]
      obtain ⟨hP, -⟩ := h
      subst hP
      simp
    · exact size_concatRowsPush ..
  · exact size_concatRowsPush ..

/-- The rows of an affine gather whose outer axes have the lengths `ts` and the strides `ss`, the
first row starting at `base`: an odometer over the outer axes, the start of each row obtained from
the start of the enclosing block by one multiplication and one addition. `row b _ acc` appends to
`acc` the row of `L` entries starting at `b`, of stride `sL`. -/
@[specialize] def affineOdo (src : Buf α) (L : Nat) (sL : Int)
    (row : (b : Int) → (∀ l < L, 0 ≤ b + l * sL ∧ b + l * sL < size src) → Buf α → Buf α) :
    (ts : List Nat) → (ss : List Int) → ss.length = ts.length → (base : Int) →
    (∀ j, InBounds j ts → ∀ l < L,
      0 ≤ base + dot j ss + l * sL ∧ base + dot j ss + l * sL < size src) →
    Buf α → Buf α
  | [], _, _, base, hb, acc => row base (fun l hl => by simpa using hb [] trivial l hl) acc
  | n :: ts, s :: ss, hl, base, hb, acc =>
    ufold n (fun i hi acc => affineOdo src L sL row ts ss (by simpa using hl) (base + i * s)
      (fun j hj l hl' => by
        have := hb (i :: j) ⟨hi, hj⟩ l hl'
        simp only [dot_cons_cons] at this
        generalize (i : Int) * s = m at *
        generalize (l : Int) * sL = m' at *
        lia) acc) acc
  | _ :: _, [], hl, _, _, acc => absurd hl (by simp)

theorem toArray_affineOdo (src : Buf α) (L : Nat) (sL : Int)
    (row : (b : Int) → (∀ l < L, 0 ≤ b + l * sL ∧ b + l * sL < size src) → Buf α → Buf α)
    (hrow : ∀ b hb acc, toArray (row b hb acc) = toArray acc ++ Array.ofFn (fun l : Fin L =>
      (toArray src)[(b + l.val * sL).toNat]'(by have := hb l l.isLt; rw [← size_eq]; lia))) :
    ∀ (ts : List Nat) (ss : List Int) (hl : ss.length = ts.length) (base : Int)
      (hb : ∀ j, InBounds j ts → ∀ l < L,
        0 ≤ base + dot j ss + l * sL ∧ base + dot j ss + l * sL < size src) (acc : Buf α),
      toArray (affineOdo src L sL row ts ss hl base hb acc) = toArray acc ++
        Array.ofFn (fun k : Fin (Shape.size ts * L) =>
          (toArray src)[(base + dot (unflattenIndex ts (k / L)) ss + ((k % L : Nat) : Int) * sL).toNat]'(by
            have := hb _ (inBounds_unflattenIndex (Nat.div_lt_of_lt_mul' k.isLt)) _ (Nat.mod_lt_of_lt_mul k.isLt)
            rw [← size_eq]
            generalize ((k % L : Nat) : Int) * sL = m at *
            lia))
  | [], ss, hl, base, hb, acc => by
    rw [affineOdo, hrow]
    congr 1
    apply Array.ext (by simp)
    intro k h₁ h₂
    have hk : k < L := by simpa using h₁
    simp only [Array.getElem_ofFn, Nat.mod_eq_of_lt hk, unflattenIndex_nil, dot_nil_left,
      Int.add_zero]
  | n :: ts, s :: ss, hl, base, hb, acc => by
    rw [affineOdo, ufold_eq_fold]
    rw [toArray_fold_chunks (K := Shape.size ts * L) n _ (fun i hi r hr =>
      (toArray src)[(base + i * s + dot (unflattenIndex ts (r / L)) ss + ((r % L : Nat) : Int) * sL).toNat]'(by
        have := hb (i :: unflattenIndex ts (r / L)) ⟨hi, inBounds_unflattenIndex (Nat.div_lt_of_lt_mul' hr)⟩
          (r % L) (Nat.mod_lt_of_lt_mul hr)
        simp only [dot_cons_cons] at this
        rw [← size_eq]
        generalize (i : Int) * s = m at *
        generalize ((r % L : Nat) : Int) * sL = m' at *
        lia))]
    · congr 1
      apply Array.ext (by simp [Shape.size_cons, Nat.mul_assoc])
      intro k h₁ h₂
      simp only [Array.getElem_ofFn]
      have e1 : k / (Shape.size ts * L) = k / L / Shape.size ts := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
      have e2 : k % (Shape.size ts * L) / L = k / L % Shape.size ts := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      have e3 : k % (Shape.size ts * L) % L = k % L := Nat.mod_mul_left_mod k _ L
      simp only [e1, e2, e3, unflattenIndex_cons, dot_cons_cons]
      congr 2
      lia
    · intro i hi acc
      exact toArray_affineOdo src L sL row hrow ts ss (by simpa using hl) _ _ acc
  | _ :: _, [], hl, _, _, _ => by simp at hl

end Storage

namespace NDArray

universe u

variable {α : Type u} [Storage α]

/-- The position, in the row-major order of `a`, of entry `l` of row `q` of an affine gather to the
shape `t'` followed by an axis of length `L`. -/
def affineRowPos (t' : Shape) (o : Int) (st' : List Int) (sL : Int) (q l : Nat) : Int :=
  o + dot (unflattenIndex t' q) st' + l * sL

theorem affineRowPos_eq {t' : Shape} {o : Int} {st' : List Int} {sL : Int} {q l : Nat}
    (hst : st'.length = t'.length) :
    affineRowPos t' o st' sL q l = o + dot (unflattenIndex t' q ++ [l]) (st' ++ [sL]) := by
  rw [affineRowPos, dot_append (by simp [hst])]
  simp
  lia

/-- `(base + l * sL).toNat`, computed with natural numbers. -/
@[inline] def rowPosNat (base sL : Int) (l : Nat) : Nat :=
  if 0 ≤ sL then base.toNat + l * sL.toNat else base.toNat - l * (-sL).toNat

theorem rowPosNat_eq {base sL : Int} {l : Nat} (hb : 0 ≤ base) (h : 0 ≤ base + l * sL) :
    rowPosNat base sL l = (base + l * sL).toNat := by
  unfold rowPosNat
  split
  · rename_i hs
    have e : ((l * sL.toNat : Nat) : Int) = (l : Int) * sL := by
      push_cast; rw [Int.toNat_of_nonneg hs]
    generalize (l : Int) * sL = m at *
    lia
  · rename_i hs
    have e : ((l * (-sL).toNat : Nat) : Int) = -((l : Int) * sL) := by
      push_cast; rw [Int.toNat_of_nonneg (by lia), Int.mul_neg]
    generalize (l : Int) * sL = m at *
    lia

theorem affineRowPos_base_nonneg {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (hst : st.length = t.length) (h : AffineValid a t o st) (ht : t ≠ []) {q l : Nat}
    (hq : q < Shape.size t.dropLast) (hl : l < t.getLast ht) :
    0 ≤ o + dot (unflattenIndex t.dropLast q) st.dropLast ∧
      0 ≤ affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l ∧
      affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l < a.shape.size := by
  have hst' : st = st.dropLast ++ [st.getLast?.getD 0] := by
    have hs0 : st ≠ [] := by rintro rfl; simp at hst; exact ht (List.eq_nil_of_length_eq_zero hst.symm)
    rw [List.getLast?_eq_some_getLast hs0, Option.getD_some]
    exact (List.dropLast_concat_getLast hs0).symm
  have hlen : st.dropLast.length = t.dropLast.length := by simp [hst]
  have key : ∀ l' (hl' : l' < t.getLast ht),
      0 ≤ affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l' ∧
        affineRowPos t.dropLast o st.dropLast (st.getLast?.getD 0) q l' < a.shape.size := by
    intro l' hl'
    rw [affineRowPos_eq hlen, ← hst']
    apply h
    have := inBounds_append (inBounds_unflattenIndex hq)
      (show InBounds [l'] [t.getLast ht] from ⟨hl', trivial⟩)
    rwa [← eq_dropLast_append_getLast ht] at this
  have h0 := key 0 (by lia)
  refine ⟨?_, key l hl⟩
  have := h0.1
  unfold affineRowPos at this
  simpa using this

/-- The positions in a row of an affine gather, `base + l * stride`, with natural numbers only. -/
structure RowPos where
  base : Nat
  up : Nat
  down : Nat
  nonneg : Bool

/-- The position of entry `l` of the row. -/
@[inline] def RowPos.at (r : RowPos) (l : Nat) : Nat :=
  if r.nonneg then r.base + l * r.up else r.base - l * r.down

/-- The positions `base + l * stride` of a row, for integers `base` and `stride`. -/
def RowPos.ofInt (base stride : Int) : RowPos :=
  ⟨base.toNat, stride.toNat, (-stride).toNat, decide (0 ≤ stride)⟩

theorem RowPos.at_ofInt (base stride : Int) (l : Nat) :
    (RowPos.ofInt base stride).at l = rowPosNat base stride l := by
  unfold RowPos.at RowPos.ofInt rowPosNat
  by_cases h : 0 ≤ stride <;> simp [h]

/-- The positions of row `q` of an affine gather to the shape `t`, with their bounds. -/
@[inline] def affineRow (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (ht : t ≠ []) (q : Nat)
    (hq : q < Shape.size t.dropLast) :
    {r : RowPos // ∀ l < t.getLast ht, r.at l < Storage.size a.buf} :=
  ⟨RowPos.ofInt (o + dot (unflattenIndex t.dropLast q) st.dropLast) (st.getLast?.getD 0), fun l hl => by
    have hb := affineRowPos_base_nonneg hst h ht hq hl
    rw [RowPos.at_ofInt, rowPosNat_eq hb.1 hb.2.1, a.size_buf]
    have := hb.2.2
    unfold affineRowPos at this
    lia⟩

/-- An affine index map is valid along each row: the positions of row `q` of the shape `t' ++ [L]`. -/
theorem AffineValid.row {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (h : AffineValid a t o st) {t' : Shape} {L : Nat} {st' : List Int} {sL : Int}
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) {q l : Nat}
    (hq : q < Shape.size t') (hl : l < L) :
    0 ≤ o + dot (unflattenIndex t' q) st' + l * sL ∧
      o + dot (unflattenIndex t' q) st' + l * sL < a.shape.size := by
  have hj : InBounds (unflattenIndex t' q ++ [l]) t := by
    rw [ht]; exact inBounds_append (inBounds_unflattenIndex hq) ⟨hl, trivial⟩
  have := h _ hj
  rw [hst, dot_append (by simp [hlen])] at this
  simp only [dot_cons_cons, dot_nil_left, Int.add_zero] at this
  lia

/-- The positions of row `q` of an affine gather to the shape `t' ++ [L]`, with their bounds. -/
@[inline] def affineRowOf (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) (q : Nat)
    (hq : q < Shape.size t') : {r : RowPos // ∀ l < L, r.at l < Storage.size a.buf} :=
  ⟨RowPos.ofInt (o + dot (unflattenIndex t' q) st') sL, fun l hl => by
    have h0 := h.row ht hst hlen hq (Nat.lt_of_le_of_lt (Nat.zero_le l) hl)
    have hb := h.row ht hst hlen hq hl
    have h0' : 0 ≤ o + dot (unflattenIndex t' q) st' := by have := h0.1; lia
    rw [RowPos.at_ofInt, rowPosNat_eq h0' hb.1, a.size_buf]
    have := hb.2
    generalize (l : Int) * sL = m at *
    lia⟩

/-- An affine index map to the shape `t' ++ [L]` is valid on the rows. -/
theorem AffineValid.rows {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (h : AffineValid a t o st) {t' : Shape} {L : Nat} {st' : List Int} {sL : Int}
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    ∀ j, InBounds j t' → ∀ l < L, 0 ≤ o + dot j st' + l * sL ∧
      o + dot j st' + l * sL < Storage.size a.buf := by
  intro j hj l hl
  have hj' : InBounds (j ++ [l]) t := by rw [ht]; exact inBounds_append hj ⟨hl, trivial⟩
  have := h _ hj'
  rw [hst, dot_append (by rw [hlen, hj.length_eq])] at this
  simp only [dot_cons_cons, dot_nil_left, Int.add_zero] at this
  rw [a.size_buf]
  generalize (l : Int) * sL = m at *
  lia

/-- A contiguous row of an affine gather: `L > 0` entries from position `b` on. -/
@[inline] def contigRow (src : Storage.Buf α) (L : Nat) (hL : 0 < L) (b : Int)
    (hb : ∀ l < L, 0 ≤ b + l * (1 : Int) ∧ b + l * (1 : Int) < Storage.size src) (acc : Storage.Buf α) :
    Storage.Buf α :=
  Storage.appendSlice acc src b.toNat L (by
    have h0 := hb 0 hL
    have h1 := hb (L - 1) (by lia)
    lia)

/-- A row of an affine gather with stride `up ≥ 0`: entry `l` at `b + l * up`. -/
@[inline] def upRow (src : Storage.Buf α) (L up : Nat) (b : Int)
    (hb : ∀ l < L, 0 ≤ b + l * (up : Int) ∧ b + l * (up : Int) < Storage.size src)
    (acc : Storage.Buf α) : Storage.Buf α :=
  let bn := b.toNat
  ufold L (fun l hl acc => Storage.push acc (Storage.get src (bn + l * up) (by
    have h0 := hb 0 (by lia)
    have h1 := hb l hl
    have e : ((l * up : Nat) : Int) = (l : Int) * (up : Int) := by push_cast; rfl
    generalize (l : Int) * (up : Int) = m at *
    generalize l * up = m' at *
    lia))) acc

/-- A row of an affine gather with stride `-down`: entry `l` at `b - l * down`. -/
@[inline] def downRow (src : Storage.Buf α) (L down : Nat) (b : Int)
    (hb : ∀ l < L, 0 ≤ b + l * -(down : Int) ∧ b + l * -(down : Int) < Storage.size src)
    (acc : Storage.Buf α) : Storage.Buf α :=
  let bn := b.toNat
  ufold L (fun l hl acc => Storage.push acc (Storage.get src (bn - l * down) (by
    have h0 := hb 0 (by lia)
    have h1 := hb l hl
    have e : ((l * down : Nat) : Int) = -((l : Int) * -(down : Int)) := by
      push_cast; rw [Int.mul_neg, Int.neg_neg]
    generalize (l : Int) * -(down : Int) = m at *
    generalize l * down = m' at *
    lia))) acc

theorem toArray_contigRow (src : Storage.Buf α) (L : Nat) (hL : 0 < L) (b : Int)
    (hb : ∀ l < L, 0 ≤ b + l * (1 : Int) ∧ b + l * (1 : Int) < Storage.size src) (acc : Storage.Buf α) :
    Storage.toArray (contigRow src L hL b hb acc) = Storage.toArray acc ++ Array.ofFn (fun l : Fin L =>
      (Storage.toArray src)[(b + l.val * (1 : Int)).toNat]'(by
        have := hb l l.isLt; rw [← Storage.size_eq]; lia)) := by
  rw [contigRow, Storage.toArray_appendSlice]
  congr 1
  apply Array.ext (by simp)
  intro l h₁ h₂
  simp only [Array.getElem_ofFn]
  have := hb 0 hL
  congr 1
  lia

theorem toArray_upRow (src : Storage.Buf α) (L up : Nat) (b : Int)
    (hb : ∀ l < L, 0 ≤ b + l * (up : Int) ∧ b + l * (up : Int) < Storage.size src) (acc : Storage.Buf α) :
    Storage.toArray (upRow src L up b hb acc) = Storage.toArray acc ++ Array.ofFn (fun l : Fin L =>
      (Storage.toArray src)[(b + l.val * (up : Int)).toNat]'(by
        have := hb l l.isLt; rw [← Storage.size_eq]
        generalize (l.val : Int) * (up : Int) = m at *
        lia)) := by
  simp only [upRow, ufold_eq_fold, Storage.get_eq']
  rw [Storage.toArray_fold_push']
  congr 1
  apply Array.ext (by simp)
  intro l h₁ h₂
  simp only [Array.getElem_ofFn]
  have hl : l < L := by simpa using h₁
  have h0 := hb 0 (by lia)
  have h1 := hb l hl
  congr 1
  have e : ((l * up : Nat) : Int) = (l : Int) * (up : Int) := by push_cast; rfl
  generalize (l : Int) * (up : Int) = m at *
  generalize l * up = m' at *
  lia

theorem toArray_downRow (src : Storage.Buf α) (L down : Nat) (b : Int)
    (hb : ∀ l < L, 0 ≤ b + l * -(down : Int) ∧ b + l * -(down : Int) < Storage.size src)
    (acc : Storage.Buf α) :
    Storage.toArray (downRow src L down b hb acc) = Storage.toArray acc ++ Array.ofFn (fun l : Fin L =>
      (Storage.toArray src)[(b + l.val * -(down : Int)).toNat]'(by
        have := hb l l.isLt; rw [← Storage.size_eq]
        generalize (l.val : Int) * -(down : Int) = m at *
        lia)) := by
  simp only [downRow, ufold_eq_fold, Storage.get_eq']
  rw [Storage.toArray_fold_push']
  congr 1
  apply Array.ext (by simp)
  intro l h₁ h₂
  simp only [Array.getElem_ofFn]
  have hl : l < L := by simpa using h₁
  have h0 := hb 0 (by lia)
  have h1 := hb l hl
  congr 1
  have e : ((l * down : Nat) : Int) = -((l : Int) * -(down : Int)) := by
    push_cast; rw [Int.mul_neg, Int.neg_neg]
  generalize (l : Int) * -(down : Int) = m at *
  generalize l * down = m' at *
  lia

theorem st_split {t : Shape} {st : List Int} (hst : st.length = t.length) (ht : t ≠ []) :
    st = st.dropLast ++ [st.getLast?.getD 0] := by
  have hs0 : st ≠ [] := by rintro rfl; simp at hst; exact ht (List.eq_nil_of_length_eq_zero hst.symm)
  rw [List.getLast?_eq_some_getLast hs0, Option.getD_some]
  exact (List.dropLast_concat_getLast hs0).symm

end NDArray

end Numeric

end

/-! ### The twins -/

public section

namespace Numeric

open Shape

namespace NDArray

universe u v

variable {α : Type u} [Storage α]

/-- The code of `gatherAffineRows`: row by row, the start of each row given by an odometer over the
outer axes (`Storage.affineOdo`). Rows of stride `1` are copied as contiguous blocks; the other rows
use a loop specialized to the sign of the stride. -/
@[specialize] def gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) : NDArray α where
  shape := t
  buf :=
    if hs : sL = 1 ∧ 0 < L then
      Storage.affineOdo a.buf L 1 (contigRow a.buf L hs.2) t' st' hlen o
        (hs.1 ▸ h.rows ht hst hlen) (Storage.empty (Shape.size t' * L))
    else if hp : 0 ≤ sL then
      let up := sL.toNat
      Storage.affineOdo a.buf L (up : Int) (upRow a.buf L up) t' st' hlen o
        (by rw [Int.toNat_of_nonneg hp]; exact h.rows ht hst hlen) (Storage.empty (Shape.size t' * L))
    else
      let down := (-sL).toNat
      Storage.affineOdo a.buf L (-(down : Int)) (downRow a.buf L down) t' st' hlen o
        (by rw [Int.toNat_of_nonneg (by lia), Int.neg_neg]; exact h.rows ht hst hlen)
        (Storage.empty (Shape.size t' * L))
  size_buf := by
    have e : Shape.size t = Shape.size t' * L := by rw [ht, size_append]; simp
    rw [e, Storage.size_eq]
    split
    · rw [Storage.toArray_affineOdo _ _ _ _ (toArray_contigRow a.buf L _)]
      simp
    · split
      · rw [Storage.toArray_affineOdo _ _ _ _ (toArray_upRow a.buf L _)]
        simp
      · rw [Storage.toArray_affineOdo _ _ _ _ (toArray_downRow a.buf L _)]
        simp

/-- The code of `gatherAffine`: row by row (`gatherAffineRowsImpl`), with one addition per entry;
rows of stride `1` are copied as contiguous blocks. -/
@[specialize] def gatherAffineImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) : NDArray α :=
  if ht : t = [] then
    ofFn t fun j hj => Storage.get a.buf (o + dot j st).toNat (h.pos hj)
  else
    a.gatherAffineRowsImpl t o st h t.dropLast (t.getLast ht) st.dropLast (st.getLast?.getD 0)
      (eq_dropLast_append_getLast ht) (st_split hst ht) (by simp [hst])

/-- `foldAffine` to the shape `t' ++ [L]`, with strides `st' ++ [sL]`: row by row. -/
@[specialize] def foldAffineRows {β : Type v} (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length)
    (op : β → α → β) (init : β) : β :=
  ufold (Shape.size t') (fun q hq acc =>
    let r := affineRowOf a t o st h t' L st' sL ht hst hlen q hq
    ufold L (fun l hl acc => op acc (Storage.get a.buf (r.val.at l) (r.property l hl))) acc) init

/-- Folds `op` over the entries of `a` at the positions `o + dot k st`, for the valid multi-indices
`k` of `t` in row-major order, without building the gathered array (`foldAffine_eq`). -/
@[specialize] def foldAffine {β : Type v} (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (op : β → α → β) (init : β) : β :=
  if ht : t = [] then (a.gatherAffineImpl t o st hst h).foldl op init
  else
    a.foldAffineRows t o st h t.dropLast (t.getLast ht) st.dropLast (st.getLast?.getD 0)
      (eq_dropLast_append_getLast ht) (st_split hst ht) (by simp [hst]) op init

/-- The array of shape `t` whose entry at `j` is `a[g j]`, for an index map `g` with an affine
certificate: it is an affine gather (`gatherAffineImpl`). -/
@[specialize] def gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) : NDArray α :=
  a.gatherAffineImpl t o st hst (affineValid_of_cert a hg hcert)

end NDArray

end Numeric
