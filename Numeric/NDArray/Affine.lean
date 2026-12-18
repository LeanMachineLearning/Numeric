/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.NDArray.Basic
public import Numeric.Properties.NDArray.Basic

/-!
# Affine gathers

Many operations move entries around along an *affine* index map: the entry of the result at the
multi-index `j` is the entry of the input at the row-major position `o + dot j st`, for an offset `o`
and one stride per axis of the result. Transposes, broadcasts, slices and the fibers of reductions are
of this kind, as NumPy's strided views.

`gatherAffine` is the specification of such a result: an `ofFn` whose entry at `j` is the entry of
the input at `o + dot j st` (`getElem_gatherAffine`). Its code, `gatherAffineImpl` (substituted by
the `@[csimp]` theorem `gatherAffine_eq_gatherAffineImpl`), builds it row by row (`gatherAffineRows`,
itself a specification with the twin `gatherAffineRowsImpl`), with no multi-index computation: the
start of each row comes from an odometer over the outer axes (`Storage.affineOdo`), rows of stride
`1` are copied as contiguous blocks, and the other rows use one multiplication and one addition per
entry. An operation uses it by proving an affine certificate: the row-major position of its source
entry, `flatIndex a.shape (g j)`, is `o + dot j st` (`flatIndex_eq_dot` computes row-major positions
as such a dot product).

The file also holds the buffer kernels of the other operations that copy entries around, each
specified against `Storage.toArray`: `Storage.appendSlice` (a contiguous block), `Storage.gather3`
(a buffer read as slabs, with one block per row at a per-row offset: gathers along an axis) and
`Storage.concatRows` (the rows of several buffers side by side: concatenations and stacks).
-/

@[expose] public section

namespace Numeric

open Shape

/-- `dot j st = j₀ * st₀ + j₁ * st₁ + ⋯`, over the common length of `j` and `st`. -/
def dot : List Nat → List Int → Int
  | j :: js, s :: ss => (j : Int) * s + dot js ss
  | _, _ => 0

@[simp] theorem dot_nil_left (st : List Int) : dot [] st = 0 := by cases st <;> rfl

@[simp] theorem dot_nil_right (j : List Nat) : dot j [] = 0 := by cases j <;> rfl

@[simp] theorem dot_cons_cons (j : Nat) (js : List Nat) (s : Int) (ss : List Int) :
    dot (j :: js) (s :: ss) = (j : Int) * s + dot js ss := rfl

theorem dot_append {j j' : List Nat} {st st' : List Int} (h : j.length = st.length) :
    dot (j ++ j') (st ++ st') = dot j st + dot j' st' := by
  induction j generalizing st with
  | nil => cases st <;> simp_all
  | cons x j ih =>
    cases st with
    | nil => simp at h
    | cons s st =>
      simp only [List.cons_append, dot_cons_cons]
      rw [ih (by simpa using h)]
      lia

/-- The row-major strides of a shape: the stride of an axis is the number of entries of the axes
after it. -/
def cstrides : Shape → List Int
  | [] => []
  | _ :: s => (size s : Int) :: cstrides s

@[simp] theorem length_cstrides (s : Shape) : (cstrides s).length = s.length := by
  induction s <;> simp_all [cstrides]

/-- The row-major position of a multi-index is its dot product with the row-major strides. -/
theorem flatIndex_eq_dot (s : Shape) (i : List Nat) : (flatIndex s i : Int) = dot i (cstrides s) := by
  induction s generalizing i with
  | nil => simp [cstrides]
  | cons n s ih =>
    cases i with
    | nil => simp [cstrides]
    | cons x i =>
      simp only [flatIndex_cons_cons, cstrides, dot_cons_cons, ← ih]
      push_cast
      rfl

/-- The row-major position in `t ++ [L]` of the multi-index `j ++ [l]`. -/
theorem flatIndex_append_singleton {t : Shape} {L : Nat} {j : List Nat} {l : Nat}
    (hj : j.length = t.length) : flatIndex (t ++ [L]) (j ++ [l]) = flatIndex t j * L + l := by
  induction t generalizing j with
  | nil => cases j <;> simp_all [flatIndex]
  | cons n t ih =>
    cases j with
    | nil => simp at hj
    | cons x j =>
      simp only [List.cons_append, flatIndex_cons_cons, ih (by simpa using hj), size_append, size_cons,
        size_nil, Nat.mul_one]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem eq_dropLast_append_getLast {t : Shape} (h : t ≠ []) : t = t.dropLast ++ [t.getLast h] :=
  (List.dropLast_concat_getLast h).symm

theorem inBounds_dropLast_append {t : Shape} {j : List Nat} (h : t ≠ []) (hj : InBounds j t) :
    InBounds j.dropLast t.dropLast ∧ j.getLast?.getD 0 < t.getLast h ∧
      j = j.dropLast ++ [j.getLast?.getD 0] := by
  have hl := hj.length_eq
  have hj0 : j ≠ [] := by rintro rfl; simp at hl; exact h (List.eq_nil_of_length_eq_zero hl.symm)
  have hjsplit : j = j.dropLast ++ [j.getLast?.getD 0] := by
    rw [List.getLast?_eq_some_getLast hj0, Option.getD_some]
    exact (List.dropLast_concat_getLast hj0).symm
  have ht := eq_dropLast_append_getLast h
  have hj' := hj
  rw [hjsplit, ht] at hj'
  have hlen : j.dropLast.length = t.dropLast.length := by simp [hl]
  exact ⟨hj'.append_left hlen, (hj'.append_right hlen).1, hjsplit⟩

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

/-- `concatRows`, by appending all the rows to an empty buffer. -/
@[inline] def concatRowsPush (P : Nat) (srcs : List (RowSrc α P)) : Buf α :=
  ufold P (fun p hp acc => appendRows p hp acc srcs) (empty (P * (srcs.map (·.len)).sum))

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
  simp only [concatRowsPush, ufold_eq_fold]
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

universe u v

variable {α : Type u} [Storage α]

/-- The validity of an affine index map from the shape `t` to the entries of `a`. -/
def AffineValid (a : NDArray α) (t : Shape) (o : Int) (st : List Int) : Prop :=
  ∀ j, InBounds j t → 0 ≤ o + dot j st ∧ o + dot j st < a.shape.size

theorem AffineValid.pos {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (h : AffineValid a t o st) {j : List Nat} (hj : InBounds j t) :
    (o + dot j st).toNat < Storage.size a.buf := by
  have := h j hj
  rw [a.size_buf]
  lia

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

theorem AffineValid.toNat_lt {a : NDArray α} {t : Shape} {o : Int} {st : List Int}
    (h : AffineValid a t o st) {j : List Nat} (hj : InBounds j t) :
    (o + dot j st).toNat < a.toArray.size := by
  have := h j hj
  rw [size_toArray]
  lia

/-- `gatherAffine` to the shape `t' ++ [L]`, with strides `st' ++ [sL]`: the entry at `j` is the
entry of `a` at the row-major position `o + dot j st`. This is the specification; the code is
`gatherAffineRowsImpl` (`gatherAffineRows_eq_gatherAffineRowsImpl`). -/
noncomputable def gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (_ht : t = t' ++ [L]) (_hst : st = st' ++ [sL]) (_hlen : st'.length = t'.length) : NDArray α :=
  ofFn t fun j hj => a.toArray[(o + dot j st).toNat]'(h.toNat_lt hj)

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

theorem st_split {t : Shape} {st : List Int} (hst : st.length = t.length) (ht : t ≠ []) :
    st = st.dropLast ++ [st.getLast?.getD 0] := by
  have hs0 : st ≠ [] := by rintro rfl; simp at hst; exact ht (List.eq_nil_of_length_eq_zero hst.symm)
  rw [List.getLast?_eq_some_getLast hs0, Option.getD_some]
  exact (List.dropLast_concat_getLast hs0).symm

theorem shape_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).shape = t := rfl

theorem toArray_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).toArray =
      Array.ofFn (fun k : Fin (Shape.size t' * L) =>
        a.toArray[(o + dot (unflattenIndex t' (k / L)) st' + (k % L : Nat) * sL).toNat]'(by
          rw [size_toArray]
          have := h.row ht hst hlen (Nat.div_lt_of_lt_mul' k.isLt) (Nat.mod_lt_of_lt_mul k.isLt)
          generalize ((k % L : Nat) : Int) * sL = m at *
          lia)) := by
  unfold gatherAffineRowsImpl
  simp only [toArray]
  split
  · rename_i hs
    rw [Storage.toArray_affineOdo _ _ _ _ (toArray_contigRow a.buf L _)]
    apply Array.ext (by simp)
    intro k h₁ h₂
    simp only [Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn, hs.1]
  · split
    · rename_i hs hp
      rw [Storage.toArray_affineOdo _ _ _ _ (toArray_upRow a.buf L _)]
      apply Array.ext (by simp)
      intro k h₁ h₂
      simp only [Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn,
        Int.toNat_of_nonneg hp]
    · rename_i hs hp
      rw [Storage.toArray_affineOdo _ _ _ _ (toArray_downRow a.buf L _)]
      apply Array.ext (by simp)
      intro k h₁ h₂
      simp only [Storage.toArray_empty, Array.empty_append, Array.getElem_ofFn,
        Int.toNat_of_nonneg (show 0 ≤ -sL by lia), Int.neg_neg]

theorem getElem_toArray_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) {j' : List Nat}
    (hj' : InBounds j' t') {l : Nat} (hl : l < L)
    (hk : flatIndex t' j' * L + l < (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).toArray.size) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).toArray[flatIndex t' j' * L + l] =
      a.toArray[(o + dot j' st' + l * sL).toNat]'(by
        rw [size_toArray]
        have := h.row ht hst hlen (flatIndex_lt hj') hl
        rw [unflattenIndex_flatIndex hj'] at this
        generalize (l : Int) * sL = m at *
        lia) := by
  have e1 : (flatIndex t' j' * L + l) / L = flatIndex t' j' := Nat.mul_add_div_of_lt hl
  have e2 : (flatIndex t' j' * L + l) % L = l := Nat.mul_add_mod_of_lt hl
  simp only [toArray_gatherAffineRowsImpl, Array.getElem_ofFn, e1, e2, unflattenIndex_flatIndex hj']

/-- The entry of `gatherAffineRowsImpl` at `j` is the entry of `a` at the row-major position
`o + dot j st`. -/
theorem getElem_gatherAffineRowsImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) (j : List Nat)
    (hj : InBounds j (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).shape) :
    (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen)[j] =
      a.toArray[(o + dot j st).toNat]'(h.toNat_lt hj) := by
  have hj' : InBounds j t := hj
  have ht0 : t ≠ [] := by rw [ht]; simp
  obtain ⟨hj1, hj2, hj3⟩ := inBounds_dropLast_append ht0 hj'
  have htd : t.dropLast = t' := by rw [ht]; simp
  have htl : t.getLast ht0 = L := by simp [ht]
  rw [htd] at hj1
  rw [htl] at hj2
  have hlen' : j.dropLast.length = t'.length := hj1.length_eq
  have hflat : flatIndex (a.gatherAffineRowsImpl t o st h t' L st' sL ht hst hlen).shape j =
      flatIndex t' j.dropLast * L + j.getLast?.getD 0 := by
    rw [shape_gatherAffineRowsImpl]
    conv => lhs; rw [ht, hj3]
    exact flatIndex_append_singleton hlen'
  rw [getElem_eq_toArray]
  simp only [hflat]
  rw [getElem_toArray_gatherAffineRowsImpl _ _ _ _ _ _ _ _ _ _ _ _ hj1 hj2]
  congr 2
  conv => rhs; rw [hj3, hst]
  rw [dot_append (by simp [hlen, hlen'])]
  simp only [dot_cons_cons, dot_nil_left, Int.add_zero]
  lia

/-- The code of `gatherAffineRows` computes `gatherAffineRows`. -/
@[csimp] theorem gatherAffineRows_eq_gatherAffineRowsImpl :
    @gatherAffineRows = @gatherAffineRowsImpl := by
  funext α _ a t o st h t' L st' sL ht hst hlen
  refine NDArray.ext rfl fun j hj _ => ?_
  rw [getElem_gatherAffineRowsImpl]
  simp [gatherAffineRows]

theorem shape_gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).shape = t := rfl

theorem toArray_gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).toArray =
      Array.ofFn (fun k : Fin (Shape.size t' * L) =>
        a.toArray[(o + dot (unflattenIndex t' (k / L)) st' + (k % L : Nat) * sL).toNat]'(by
          rw [size_toArray]
          have := h.row ht hst hlen (Nat.div_lt_of_lt_mul' k.isLt) (Nat.mod_lt_of_lt_mul k.isLt)
          generalize ((k % L : Nat) : Int) * sL = m at *
          lia)) := by
  rw [gatherAffineRows_eq_gatherAffineRowsImpl]
  exact toArray_gatherAffineRowsImpl ..

theorem getElem_toArray_gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) {j' : List Nat}
    (hj' : InBounds j' t') {l : Nat} (hl : l < L)
    (hk : flatIndex t' j' * L + l < (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).toArray.size) :
    (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).toArray[flatIndex t' j' * L + l] =
      a.toArray[(o + dot j' st' + l * sL).toNat]'(by
        rw [size_toArray]
        have := h.row ht hst hlen (flatIndex_lt hj') hl
        rw [unflattenIndex_flatIndex hj'] at this
        generalize (l : Int) * sL = m at *
        lia) := by
  have e1 : (flatIndex t' j' * L + l) / L = flatIndex t' j' := Nat.mul_add_div_of_lt hl
  have e2 : (flatIndex t' j' * L + l) % L = l := Nat.mul_add_mod_of_lt hl
  simp only [toArray_gatherAffineRows, Array.getElem_ofFn, e1, e2, unflattenIndex_flatIndex hj']

/-- The array of shape `t` whose entry at `j` is the entry of `a` at the row-major position
`o + dot j st`. This is the specification; the code is `gatherAffineImpl`
(`gatherAffine_eq_gatherAffineImpl`). -/
noncomputable def gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (_hst : st.length = t.length) (h : AffineValid a t o st) : NDArray α :=
  ofFn t fun j hj => a.toArray[(o + dot j st).toNat]'(h.toNat_lt hj)

/-- The code of `gatherAffine`: row by row (`gatherAffineRows`), with one addition per entry; rows
of stride `1` are copied as contiguous blocks. -/
@[specialize] def gatherAffineImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) : NDArray α :=
  if ht : t = [] then
    ofFn t fun j hj => Storage.get a.buf (o + dot j st).toNat (h.pos hj)
  else
    a.gatherAffineRows t o st h t.dropLast (t.getLast ht) st.dropLast (st.getLast?.getD 0)
      (eq_dropLast_append_getLast ht) (st_split hst ht) (by simp [hst])

theorem shape_gatherAffineImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) :
    (a.gatherAffineImpl t o st hst h).shape = t := by
  unfold gatherAffineImpl
  split <;> rfl

theorem getElem_gatherAffineImpl (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (j : List Nat)
    (hj : InBounds j (a.gatherAffineImpl t o st hst h).shape) :
    (a.gatherAffineImpl t o st hst h)[j] =
      a.toArray[(o + dot j st).toNat]'(h.toNat_lt (by rwa [shape_gatherAffineImpl] at hj)) := by
  by_cases ht : t = []
  · have e : a.gatherAffineImpl t o st hst h =
        ofFn t fun j hj => Storage.get a.buf (o + dot j st).toNat (h.pos hj) := by
      simp only [gatherAffineImpl, ht, ↓reduceDIte]
    rw [getElem_of_eq e, getElem_ofFn, Storage.get_eq']
    rfl
  · have e : a.gatherAffineImpl t o st hst h =
        a.gatherAffineRows t o st h t.dropLast (t.getLast ht) st.dropLast (st.getLast?.getD 0)
          (eq_dropLast_append_getLast ht) (st_split hst ht) (by simp [hst]) := by
      simp only [gatherAffineImpl, ht, ↓reduceDIte]
    rw [getElem_of_eq e]
    simp [gatherAffineRows]

/-- The code of `gatherAffine` computes `gatherAffine`. -/
@[csimp] theorem gatherAffine_eq_gatherAffineImpl : @gatherAffine = @gatherAffineImpl := by
  funext α _ a t o st hst h
  refine NDArray.ext (shape_gatherAffineImpl a t o st hst h).symm fun j hj _ => ?_
  rw [getElem_gatherAffineImpl]
  simp [gatherAffine]

@[simp] theorem shape_gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) :
    (a.gatherAffine t o st hst h).shape = t := rfl

/-- The entry of an affine gather at `j` is the entry of `a` at the row-major position
`o + dot j st`. -/
theorem getElem_gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (j : List Nat)
    (hj : InBounds j (a.gatherAffine t o st hst h).shape) :
    (a.gatherAffine t o st hst h)[j] =
      a.toArray[(o + dot j st).toNat]'(by
        rw [size_toArray]; have := h j (by simpa using hj); lia) := by
  simp [gatherAffine]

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
  if ht : t = [] then (a.gatherAffine t o st hst h).foldl op init
  else
    a.foldAffineRows t o st h t.dropLast (t.getLast ht) st.dropLast (st.getLast?.getD 0)
      (eq_dropLast_append_getLast ht) (st_split hst ht) (by simp [hst]) op init

/-- An affine gather whose certificate holds: the entry at `j` is `a[g j]`. -/
theorem getElem_gatherAffine_of_cert (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) (j : List Nat)
    (hj : InBounds j (a.gatherAffine t o st hst h).shape) :
    (a.gatherAffine t o st hst h)[j] = a[g j]'(hg j (by simpa using hj)) := by
  have hj' : InBounds j t := by simpa using hj
  rw [getElem_gatherAffine, getElem_eq_toArray]
  congr 1
  have := hcert j hj'
  lia

theorem affineValid_of_cert (a : NDArray α) {t : Shape} {o : Int} {st : List Int}
    {g : List Nat → List Nat} (hg : ∀ j, InBounds j t → InBounds (g j) a.shape)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) :
    AffineValid a t o st := by
  intro j hj
  rw [← hcert j hj]
  have := flatIndex_lt (hg j hj)
  lia

/-- The array of shape `t` whose entry at `j` is `a[g j]`, for an index map `g` with an affine
certificate: it is an affine gather. -/
@[specialize] def gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) : NDArray α :=
  a.gatherAffine t o st hst (affineValid_of_cert a hg hcert)

@[simp] theorem shape_gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) :
    (a.gatherCert t g hg o st hst hcert).shape = t :=
  shape_gatherAffine ..

@[simp] theorem getElem_gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) (j : List Nat)
    (hj : InBounds j (a.gatherCert t g hg o st hst hcert).shape) :
    (a.gatherCert t g hg o st hst hcert)[j] = a[g j]'(hg j (by simpa using hj)) :=
  getElem_gatherAffine_of_cert a t o st hst _ g hg hcert j hj

end NDArray

theorem dot_replicate_zero (j : List Nat) (k : Nat) : dot j (List.replicate k 0) = 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih => cases j <;> simp_all [List.replicate]

theorem dot_eq_of_length {j : List Nat} {st : List Int} (k : Nat) (h : k ≤ j.length) :
    dot j (List.replicate k 0 ++ st) = dot (j.drop k) st := by
  conv => lhs; rw [← List.take_append_drop k j]
  rw [dot_append (by simp; lia), dot_replicate_zero, Int.zero_add]

end Numeric
