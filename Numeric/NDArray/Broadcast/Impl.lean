/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast.Defs
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
import all Numeric.NDArray.Affine

/-!
# The code of broadcasting

The twins of the specifications of `Numeric.NDArray.Broadcast`, where the `@[csimp]` theorems
substitute them in compiled code: `broadcastToImpl` is an affine gather with the broadcasting
strides (`broadcastStrides`); `broadcastIfNeededImpl` returns its argument when it already has the
shape; `zipWithImpl` and `zipWithSameImpl` read the broadcast arguments row by row without
materializing them, with the kernels `zipWithRows`, `zipWithIntoLeft` and `zipWithIntoRight`.

The kernels compute the positions of the first entries of all the rows in the buffer of an argument
once per call, in a table (`rowBases`, by an odometer over the axes before the last), and step along
each row by `bcastStep` (`bcastPos`). Their theorems are in
`Numeric.Properties.NDArray.Broadcast.Impl`.
-/

public section

universe u v w

namespace Numeric

/-! ### Strides -/

open Shape

/-- The strides of broadcasting the shape `s` to a shape with `rlen` axes: `0` along the leading
axes and the axes of `s` of length `1`, the row-major strides of `s` elsewhere. -/
@[expose] def broadcastStrides (s : Shape) (rlen : Nat) : List Int :=
  List.replicate (rlen - s.length) 0 ++
    List.zipWith (fun n c => if n = 1 then 0 else c) s (cstrides s)

theorem length_broadcastStrides {s : Shape} {rlen : Nat} (h : s.length ≤ rlen) :
    (broadcastStrides s rlen).length = rlen := by
  simp [broadcastStrides]
  lia

theorem dot_broadcastIndexAux : ∀ (s : Shape) (j : List Nat), j.length = s.length →
    dot (broadcastIndexAux s j) (cstrides s) =
      dot j (List.zipWith (fun n c => if n = 1 then 0 else c) s (cstrides s))
  | [], [], _ => by simp [broadcastIndexAux]
  | n :: s, x :: j, h => by
    simp only [broadcastIndexAux, cstrides, List.zipWith_cons_cons, dot_cons_cons]
    rw [dot_broadcastIndexAux s j (by simpa using h)]
    split <;> simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The broadcasting certificate: the row-major position of the source entry of `j` is the dot
product of `j` with the broadcasting strides. -/
theorem flatIndex_broadcastIndex {s : Shape} {j : List Nat} (h : s.length ≤ j.length) :
    (flatIndex s (broadcastIndex s j) : Int) = 0 + dot j (broadcastStrides s j.length) := by
  rw [flatIndex_eq_dot, broadcastIndex, dot_broadcastIndexAux _ _ (by simp; lia), broadcastStrides,
    dot_eq_of_length _ (by lia), Int.zero_add]

theorem nonneg_of_mem_cstrides : ∀ {s : Shape} {x : Int}, x ∈ cstrides s → 0 ≤ x
  | [], _, h => by simp [cstrides] at h
  | _ :: s, x, h => by
    simp only [cstrides, List.mem_cons] at h
    rcases h with rfl | h
    · lia
    · exact nonneg_of_mem_cstrides h

theorem nonneg_of_mem_broadcastStrides {s : Shape} {rlen : Nat} {x : Int}
    (h : x ∈ broadcastStrides s rlen) : 0 ≤ x := by
  simp only [broadcastStrides, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | h
  · exact Int.le_refl 0
  · rw [List.mem_iff_getElem] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [List.getElem_zipWith]
    split
    · exact Int.le_refl 0
    · exact nonneg_of_mem_cstrides (List.getElem_mem _)

/-! ### Broadcasting row by row

The broadcasting kernels combine arrays broadcast to a shape `r ≠ []` without materializing the
broadcast arrays. Row `q` of the result holds the entries at `unflattenIndex r.dropLast q ++ [l]`;
the source entry of the entry `l` of the row is at position `bcastPos base step l = base + l * step`
in the buffer of an argument, where `base = bcastRowBase s r q` is computed once per row and
`step = bcastStep s r` (`0` along a broadcast axis, `1` otherwise) once per call. -/

/-- The broadcasting strides of `s` to `r`, without the last axis: the strides between rows. -/
def bcastRowStrides (s r : Shape) : List Int := (broadcastStrides s r.length).dropLast

/-- The position of the first entry of row `q` of the shape `rd ++ [n]`, for the strides `st` of the
axes of `rd`. The kernels compute `rd` and `st` once per call and this once per row. -/
def rowBase (rd : Shape) (st : List Int) (q : Nat) : Nat := (dot (unflattenIndex rd q) st).toNat

/-- The position, in the buffer of an array of shape `s` broadcast to `r`, of the first entry of row
`q` of `r`. -/
abbrev bcastRowBase (s r : Shape) (q : Nat) : Nat := rowBase r.dropLast (bcastRowStrides s r) q

/-- Pushes to `acc` the positions `(base + dot j st).toNat` of the multi-indices `j` of the shape
`ts`, in row-major order: an odometer over the axes of `ts`, with one multiplication and one
addition per axis and position instead of a multi-index per position. -/
def pushRowBases : (ts : Shape) → (st : List Int) → (base : Int) → Array Nat → Array Nat
  | [], _, base, acc => acc.push base.toNat
  | n :: ts, s :: st, base, acc =>
    ufold n (fun i _ acc => pushRowBases ts st (base + (i : Int) * s) acc) acc
  | _ :: _, [], _, acc => acc

/-- A fold whose steps each append `K` entries to an array appends them all, in order. -/
theorem fold_append_chunks {K : Nat} : ∀ (n : Nat) (step : (q : Nat) → q < n → Array Nat → Array Nat)
    (A : (q : Nat) → q < n → (r : Nat) → r < K → Nat)
    (_ : ∀ q hq acc, step q hq acc = acc ++ Array.ofFn (fun r : Fin K => A q hq r.val r.isLt))
    (acc : Array Nat),
    Nat.fold n step acc = acc ++ Array.ofFn (fun k : Fin (n * K) =>
      A (k / K) (Nat.div_lt_of_lt_mul' k.isLt) (k % K) (Nat.mod_lt_of_lt_mul k.isLt)) :=
  Storage.toArray_fold_chunks (α := Nat)

theorem pushRowBases_eq : ∀ (ts : Shape) (st : List Int) (base : Int) (acc : Array Nat),
    st.length = ts.length →
    pushRowBases ts st base acc = acc ++ Array.ofFn (fun q : Fin (Shape.size ts) =>
      (base + dot (unflattenIndex ts q) st).toNat)
  | [], st, base, acc, _ => by
    have e : pushRowBases [] st base acc = acc.push base.toNat := by rw [pushRowBases]
    have e' : Array.ofFn (fun q : Fin (Shape.size []) => (base + dot (unflattenIndex [] q) st).toNat) =
        #[base.toNat] := by
      apply Array.ext (by simp)
      intro k h₁ h₂
      have hk : k = 0 := by simp at h₁; lia
      subst hk
      simp
    rw [e, e', Array.push_eq_append]
  | n :: ts, s :: st, base, acc, hl => by
    rw [pushRowBases, ufold_eq_fold, fold_append_chunks (K := Shape.size ts) n _
      (fun i _ r _ => (base + (i : Int) * s + dot (unflattenIndex ts r) st).toNat)
      (fun i _ acc => pushRowBases_eq ts st _ acc (by simpa using hl))]
    congr 1
    apply Array.ext (by simp [Shape.size_cons])
    intro k h₁ h₂
    simp only [Array.getElem_ofFn, unflattenIndex_cons, dot_cons_cons]
    congr 1
    lia
  | _ :: _, [], _, _, hl => by simp at hl

/-- The positions `rowBase rd st q` of all the rows `q < size rd`, in a table, computed by an
odometer (`pushRowBases`). -/
def rowBases (rd : Shape) (st : List Int) : Array Nat :=
  pushRowBases rd st 0 (Array.emptyWithCapacity (Shape.size rd))

theorem size_rowBases {rd : Shape} {st : List Int} (h : st.length = rd.length) :
    (rowBases rd st).size = Shape.size rd := by
  simp [rowBases, pushRowBases_eq rd st 0 _ h]

@[simp] theorem getElem_rowBases {rd : Shape} {st : List Int} (h : st.length = rd.length) (q : Nat)
    (hq : q < (rowBases rd st).size) : (rowBases rd st)[q] = rowBase rd st q := by
  simp only [rowBases, pushRowBases_eq rd st 0 _ h, rowBase]
  simp

theorem length_bcastRowStrides {s r : Shape} (h : s.length ≤ r.length) :
    (bcastRowStrides s r).length = r.dropLast.length := by
  simp [bcastRowStrides, length_broadcastStrides h]

namespace Storage

variable {γ : Type w} [Storage γ]

/-- The rows of a combination of two arrays whose outer axes have the lengths `ts`, with the strides
`sa` and `sb` in the buffers of the two arrays, the first row starting at `pa` and `pb`: an odometer
over the outer axes, the starts of each row obtained from those of the enclosing block by one
multiplication and one addition each. `row pa pb _ acc` appends to `acc` the row starting at `pa`
and `pb`, which satisfy `ok`. -/
@[specialize] def zipOdo (ok : Int → Int → Prop) (row : (pa pb : Int) → ok pa pb → Buf γ → Buf γ) :
    (ts : List Nat) → (sa sb : List Int) → sa.length = ts.length → sb.length = ts.length →
    (pa pb : Int) → (∀ j, InBounds j ts → ok (pa + dot j sa) (pb + dot j sb)) → Buf γ → Buf γ
  | [], _, _, _, _, pa, pb, h, acc => row pa pb (by simpa using h [] trivial) acc
  | n :: ts, x :: sa, y :: sb, hla, hlb, pa, pb, h, acc =>
    ufold n (fun i hi acc => zipOdo ok row ts sa sb (by simpa using hla) (by simpa using hlb)
      (pa + i * x) (pb + i * y) (fun j hj => by
        have := h (i :: j) ⟨hi, hj⟩
        simp only [dot_cons_cons] at this
        rwa [Int.add_assoc, Int.add_assoc]) acc) acc
  | _ :: _, [], _, hla, _, _, _, _, _ => absurd hla (by simp)
  | _ :: _, _ :: _, [], _, hlb, _, _, _, _ => absurd hlb (by simp)

theorem toArray_zipOdo (ok : Int → Int → Prop) (row : (pa pb : Int) → ok pa pb → Buf γ → Buf γ)
    {L : Nat} (g : (pa pb : Int) → ok pa pb → (l : Nat) → l < L → γ)
    (hrow : ∀ pa pb hok acc, toArray (row pa pb hok acc) =
      toArray acc ++ Array.ofFn (fun l : Fin L => g pa pb hok l.1 l.2)) :
    ∀ (ts : List Nat) (sa sb : List Int) (hla : sa.length = ts.length)
      (hlb : sb.length = ts.length) (pa pb : Int)
      (h : ∀ j, InBounds j ts → ok (pa + dot j sa) (pb + dot j sb)) (acc : Buf γ),
      toArray (zipOdo ok row ts sa sb hla hlb pa pb h acc) = toArray acc ++
        Array.ofFn (fun k : Fin (Shape.size ts * L) =>
          g (pa + dot (unflattenIndex ts (k / L)) sa) (pb + dot (unflattenIndex ts (k / L)) sb)
            (h _ (inBounds_unflattenIndex (Nat.div_lt_of_lt_mul' k.isLt))) (k % L)
            (Nat.mod_lt_of_lt_mul k.isLt))
  | [], sa, sb, _, _, pa, pb, h, acc => by
    rw [zipOdo, hrow]
    congr 1
    apply Array.ext (by simp)
    intro k h₁ h₂
    have hk : k < L := by simpa using h₁
    simp only [Array.getElem_ofFn]
    have e : ∀ x x' y y' (p : ok x y) (p' : ok x' y') l l' (hl : l < L) (hl' : l' < L),
        x = x' → y = y' → l = l' → g x y p l hl = g x' y' p' l' hl' := by
      intros; subst_vars; rfl
    exact e _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (Nat.mod_eq_of_lt hk).symm
  | n :: ts, x :: sa, y :: sb, hla, hlb, pa, pb, h, acc => by
    rw [zipOdo, ufold_eq_fold]
    rw [toArray_fold_chunks (K := Shape.size ts * L) n _ (fun i hi r hr =>
      g (pa + i * x + dot (unflattenIndex ts (r / L)) sa) (pb + i * y + dot (unflattenIndex ts (r / L)) sb)
        (by
          have := h (i :: unflattenIndex ts (r / L))
            ⟨hi, inBounds_unflattenIndex (Nat.div_lt_of_lt_mul' hr)⟩
          simp only [dot_cons_cons] at this
          rwa [Int.add_assoc, Int.add_assoc]) (r % L) (Nat.mod_lt_of_lt_mul hr))]
    · congr 1
      apply Array.ext (by simp [Shape.size_cons, Nat.mul_assoc])
      intro k h₁ h₂
      simp only [Array.getElem_ofFn]
      have e1 : k / (Shape.size ts * L) = k / L / Shape.size ts := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
      have e2 : k % (Shape.size ts * L) / L = k / L % Shape.size ts := by
        rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
      have e3 : k % (Shape.size ts * L) % L = k % L := Nat.mod_mul_left_mod k _ L
      have e : ∀ x x' y y' (p : ok x y) (p' : ok x' y') l l' (hl : l < L) (hl' : l' < L),
          x = x' → y = y' → l = l' → g x y p l hl = g x' y' p' l' hl' := by
        intros; subst_vars; rfl
      apply e
      · simp only [e1, e2, unflattenIndex_cons, dot_cons_cons]; lia
      · simp only [e1, e2, unflattenIndex_cons, dot_cons_cons]; lia
      · exact e3
    · intro i hi acc
      exact toArray_zipOdo ok row g hrow ts sa sb (by simpa using hla) (by simpa using hlb) _ _ _ acc
  | _ :: _, [], _, hla, _, _, _, _, _ => by simp at hla
  | _ :: _, _ :: _, [], _, hlb, _, _, _, _ => by simp at hlb

end Storage

/-- The distance, in the buffer of an array of shape `s` broadcast to `r`, between the source
entries of two consecutive entries along the last axis of `r`. -/
def bcastStep (s r : Shape) : Nat := ((broadcastStrides s r.length).getLast?.getD 0).toNat

/-- `base + l * step`, without a multiplication when `step` is `0` or `1`, which are the steps of
broadcasting. -/
@[inline] def bcastPos (base step l : Nat) : Nat :=
  if step = 0 then base else if step = 1 then base + l else base + l * step

theorem bcastPos_eq_add (base step l : Nat) : bcastPos base step l = base + l * step := by
  unfold bcastPos
  split
  · subst_vars; simp
  · split
    · subst_vars; simp
    · rfl

@[simp] theorem bcastPos_zero (base step : Nat) : bcastPos base step 0 = base := by
  simp [bcastPos_eq_add]

theorem bcastPos_bcastRowBase {s r : Shape} (h : s.length ≤ r.length) (hr : r ≠ []) (q l : Nat) :
    bcastPos (bcastRowBase s r q) (bcastStep s r) l =
      flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l])) := by
  have hr0 : 0 < r.length := List.length_pos_iff.2 hr
  have key : ∀ l' : Nat, (flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l'])) : Int) =
      0 + dot (unflattenIndex r.dropLast q ++ [l']) (broadcastStrides s r.length) := by
    intro l'
    have hl : (unflattenIndex r.dropLast q ++ [l']).length = r.length := by simp; lia
    rw [flatIndex_broadcastIndex (by rw [hl]; exact h), hl]
  have hnonneg : ∀ x ∈ broadcastStrides s r.length, 0 ≤ x := fun _ hx =>
    nonneg_of_mem_broadcastStrides hx
  have hlen : (broadcastStrides s r.length).length = r.length := length_broadcastStrides h
  unfold bcastRowBase rowBase bcastRowStrides bcastStep
  generalize broadcastStrides s r.length = st at key hnonneg hlen ⊢
  have hst0 : st ≠ [] := by
    intro h0; rw [h0] at hlen; exact hr (List.eq_nil_of_length_eq_zero hlen.symm)
  have hsplit : st = st.dropLast ++ [st.getLast?.getD 0] := by
    rw [List.getLast?_eq_some_getLast hst0, Option.getD_some]
    exact (List.dropLast_concat_getLast hst0).symm
  have hj' : (unflattenIndex r.dropLast q).length = st.dropLast.length := by simp [hlen]
  have key' : ∀ l' : Nat, (flatIndex s (broadcastIndex s (unflattenIndex r.dropLast q ++ [l'])) : Int) =
      dot (unflattenIndex r.dropLast q) st.dropLast + l' * st.getLast?.getD 0 := by
    intro l'
    rw [key l']
    conv => lhs; rw [hsplit]
    rw [dot_append hj']
    simp
  have h0 := key' 0
  have hsL : 0 ≤ st.getLast?.getD 0 := by
    cases hl : st.getLast? with
    | none => exact Int.le_refl 0
    | some x => exact hnonneg x (List.mem_of_getLast? hl)
  rw [bcastPos_eq_add]
  have := key' l
  simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero] at h0
  have hb : 0 ≤ dot (unflattenIndex r.dropLast q) st.dropLast := by
    rw [← h0]; exact Int.natCast_nonneg _
  have e : ((l * (st.getLast?.getD 0).toNat : Nat) : Int) = (l : Int) * st.getLast?.getD 0 := by
    push_cast; rw [Int.toNat_of_nonneg hsL]
  generalize (l : Int) * st.getLast?.getD 0 = m at *
  lia

theorem inBounds_unflattenIndex_append {r : Shape} (hr : r ≠ []) {q l : Nat}
    (hq : q < size r.dropLast) (hl : l < r.getLast hr) :
    InBounds (unflattenIndex r.dropLast q ++ [l]) r := by
  have := inBounds_append (inBounds_unflattenIndex hq) (show InBounds [l] [r.getLast hr] from ⟨hl, trivial⟩)
  rwa [← eq_dropLast_append_getLast hr] at this

theorem bcastPos_lt {s r : Shape} (h : BroadcastsTo s r) (hr : r ≠ []) {q l : Nat}
    (hq : q < size r.dropLast) (hl : l < r.getLast hr) :
    bcastPos (bcastRowBase s r q) (bcastStep s r) l < size s := by
  rw [bcastPos_bcastRowBase h.1 hr]
  exact flatIndex_lt (inBounds_broadcastIndex h (inBounds_unflattenIndex_append hr hq hl))

/-! ### Twins and kernels -/

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- `broadcastTo` as an affine gather, computed row by row. -/
@[specialize] def broadcastToImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  a.gatherCert r (broadcastIndex a.shape) (fun _ hj => inBounds_broadcastIndex h hj) 0
    (broadcastStrides a.shape r.length) (length_broadcastStrides h.1) fun j hj => by
      rw [flatIndex_broadcastIndex (by rw [hj.length_eq]; exact h.1), hj.length_eq]

@[simp] theorem shape_broadcastToImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastToImpl r h).shape = r := by
  unfold broadcastToImpl
  exact shape_gatherCert ..

/-- `broadcastIfNeeded`, returning `a` itself if it already has the shape `r`. -/
@[specialize] def broadcastIfNeededImpl (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  if a.shape = r then a else a.broadcastToImpl r h

@[simp] theorem shape_broadcastIfNeededImpl (a : NDArray α) (r : Shape)
    (h : BroadcastsTo a.shape r) : (a.broadcastIfNeededImpl r h).shape = r := by
  unfold broadcastIfNeededImpl
  split
  · assumption
  · exact shape_broadcastToImpl a r h

/-- The condition on the first positions `pa` and `pb` of a row of `zipWithRows` in the buffers of
`a` and `b`: the positions of all the entries of the row are in the buffers. -/
abbrev RowOk (a : NDArray α) (b : NDArray β) (n sa sb : Nat) (pa pb : Int) : Prop :=
  ∀ l < n, bcastPos pa.toNat sa l < Storage.size a.buf ∧ bcastPos pb.toNat sb l < Storage.size b.buf

/-- A row of `zipWithRows`: the `n` entries `f x y` for the entries `x` of `a` and `y` of `b` at the
positions `bcastPos pa sa l` and `bcastPos pb sb l`. An argument constant along the row (step `0`)
is read once. -/
@[inline] def zipRow (f : α → β → γ) (a : NDArray α) (b : NDArray β) (n sa sb : Nat) (pa pb : Int)
    (hok : RowOk a b n sa sb pa pb) (acc : Storage.Buf γ) : Storage.Buf γ :=
  let xa := pa.toNat
  let xb := pb.toNat
  if h : sb = 0 ∧ 0 < n then
    let y := Storage.get b.buf xb (by have := (hok 0 h.2).2; rwa [bcastPos_zero] at this)
    ufold n (fun l hl acc => Storage.push acc (f (Storage.get a.buf (bcastPos xa sa l) (hok l hl).1)
      y)) acc
  else if h : sa = 0 ∧ 0 < n then
    let x := Storage.get a.buf xa (by have := (hok 0 h.2).1; rwa [bcastPos_zero] at this)
    ufold n (fun l hl acc => Storage.push acc (f x
      (Storage.get b.buf (bcastPos xb sb l) (hok l hl).2))) acc
  else
    ufold n (fun l hl acc => Storage.push acc (f (Storage.get a.buf (bcastPos xa sa l) (hok l hl).1)
      (Storage.get b.buf (bcastPos xb sb l) (hok l hl).2))) acc

theorem toArray_zipRow (f : α → β → γ) (a : NDArray α) (b : NDArray β) (n sa sb : Nat)
    (pa pb : Int) (hok : RowOk a b n sa sb pa pb) (acc : Storage.Buf γ) :
    Storage.toArray (zipRow f a b n sa sb pa pb hok acc) = Storage.toArray acc ++
      Array.ofFn (fun l : Fin n => f (Storage.get a.buf (bcastPos pa.toNat sa l) (hok l l.2).1)
        (Storage.get b.buf (bcastPos pb.toNat sb l) (hok l l.2).2)) := by
  rw [zipRow]
  dsimp only
  split
  · rename_i h
    rw [ufold_eq_fold, Storage.toArray_fold_push']
    congr 2
    funext l
    congr 1
    simp only [Storage.get_eq']
    exact getElem_congr_idx (by rw [h.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero])
  · split
    · rename_i h
      rw [ufold_eq_fold, Storage.toArray_fold_push']
      congr 2
      funext l
      congr 1
      simp only [Storage.get_eq']
      exact getElem_congr_idx (by rw [h.1, bcastPos_eq_add, Nat.mul_zero, Nat.add_zero])
    · rw [ufold_eq_fold, Storage.toArray_fold_push']

theorem rowOk_bcast {a : NDArray α} {b : NDArray β} {r : Shape} (ha : BroadcastsTo a.shape r)
    (hb : BroadcastsTo b.shape r) (hr : r ≠ []) (j : List Nat) (hj : InBounds j r.dropLast) :
    RowOk a b (r.getLast hr) (bcastStep a.shape r) (bcastStep b.shape r)
      (0 + dot j (bcastRowStrides a.shape r)) (0 + dot j (bcastRowStrides b.shape r)) := by
  intro l hl
  have hq := flatIndex_lt hj
  have e : ∀ st : List Int, (0 + dot j st).toNat = rowBase r.dropLast st (flatIndex r.dropLast j) := by
    intro st; rw [rowBase, unflattenIndex_flatIndex hj, Int.zero_add]
  rw [e, e, a.size_buf, b.size_buf]
  exact ⟨bcastPos_lt ha hr hq hl, bcastPos_lt hb hr hq hl⟩

/-- Combines `a` and `b` entry by entry after broadcasting them to the shape `r ≠ []`, row by row,
without materializing the broadcast arrays: the starts of the rows in the two buffers come from an
odometer over the axes before the last (`Storage.zipOdo`). -/
@[specialize] def zipWithRows (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) : NDArray γ :=
  let sa := bcastStep a.shape r
  let sb := bcastStep b.shape r
  { shape := r
    buf := Storage.zipOdo (RowOk a b (r.getLast hr) sa sb) (zipRow f a b (r.getLast hr) sa sb)
      r.dropLast (bcastRowStrides a.shape r) (bcastRowStrides b.shape r)
      (length_bcastRowStrides ha.1) (length_bcastRowStrides hb.1) 0 0 (rowOk_bcast ha hb hr)
      (Storage.empty (Shape.size r))
    size_buf := by
      rw [Storage.size_eq, Storage.toArray_zipOdo _ _
        (fun pa pb (hok : RowOk a b (r.getLast hr) sa sb pa pb) l hl =>
          f (Storage.get a.buf (bcastPos pa.toNat sa l) (hok l hl).1)
            (Storage.get b.buf (bcastPos pb.toNat sb l) (hok l hl).2))
        (toArray_zipRow f a b _ _ _)]
      conv => rhs; rw [eq_dropLast_append_getLast hr]
      rw [size_append]
      simp }

theorem size_eq_size_dropLast_mul {r : Shape} (hr : r ≠ []) :
    Shape.size r = Shape.size r.dropLast * r.getLast hr := by
  conv => lhs; rw [eq_dropLast_append_getLast hr]
  rw [size_append]
  simp

/-- The position of the first entry of a row in the buffer of `b`, with the bounds of the positions
of the row's entries. -/
abbrev RowBase (b : NDArray β) (n sb : Nat) :=
  {p : Nat // ∀ l < n, bcastPos p sb l < Storage.size b.buf}

/-- Combines `a`, of shape `r ≠ []`, with `b` broadcast to `r`, entry by entry, row by row, in place
in the buffer of `a` when it is not shared. -/
@[specialize] def zipWithIntoLeft (f : α → β → α) (a : NDArray α) (b : NDArray β) (r : Shape)
    (har : a.shape = r) (hb : BroadcastsTo b.shape r) (hr : r ≠ []) : NDArray α :=
  let sb := bcastStep b.shape r
  -- The first position of each row in the buffer of `b`, computed once by an odometer.
  let tb := rowBases r.dropLast (bcastRowStrides b.shape r)
  if h0 : sb = 0 ∧ 0 < r.getLast hr then
    -- `b` is constant along each row: read its entry once per row.
    { shape := r
      buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
        (fun q hq => Storage.get b.buf (tb[q]'(by
          rw [size_rowBases (length_bcastRowStrides hb.1)]; exact hq)) (by
          have := bcastPos_lt hb hr hq h0.2
          rw [bcastPos_zero] at this
          simp only [tb, getElem_rowBases (length_bcastRowStrides hb.1)]
          rw [b.size_buf]; exact this))
        (fun y _ _ x => f x y)
        a.buf (by rw [a.size_buf, har, size_eq_size_dropLast_mul hr])
      size_buf := by rw [Storage.size_mapRowsSame, a.size_buf, har] }
  else
  { shape := r
    buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨tb[q]'(by rw [size_rowBases (length_bcastRowStrides hb.1)]; exact hq),
        fun _ hl => by
          simp only [tb, getElem_rowBases (length_bcastRowStrides hb.1)]
          exact b.size_buf ▸ bcastPos_lt hb hr hq hl⟩ :
        RowBase b (r.getLast hr) sb))
      (fun p l hl x => f x (Storage.get b.buf (bcastPos p.1 sb l) (p.2 l hl)))
      a.buf (by rw [a.size_buf, har, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf, har] }

/-- Combines `a` broadcast to `r ≠ []` with `b`, of shape `r`, entry by entry, row by row, in place
in the buffer of `b` when it is not shared. -/
@[specialize] def zipWithIntoRight (f : α → β → β) (a : NDArray α) (b : NDArray β) (r : Shape)
    (ha : BroadcastsTo a.shape r) (hbr : b.shape = r) (hr : r ≠ []) : NDArray β :=
  let sa := bcastStep a.shape r
  -- The first position of each row in the buffer of `a`, computed once by an odometer.
  let ta := rowBases r.dropLast (bcastRowStrides a.shape r)
  if h0 : sa = 0 ∧ 0 < r.getLast hr then
    -- `a` is constant along each row: read its entry once per row.
    { shape := r
      buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
        (fun q hq => Storage.get a.buf (ta[q]'(by
          rw [size_rowBases (length_bcastRowStrides ha.1)]; exact hq)) (by
          have := bcastPos_lt ha hr hq h0.2
          rw [bcastPos_zero] at this
          simp only [ta, getElem_rowBases (length_bcastRowStrides ha.1)]
          rw [a.size_buf]; exact this))
        (fun x _ _ y => f x y)
        b.buf (by rw [b.size_buf, hbr, size_eq_size_dropLast_mul hr])
      size_buf := by rw [Storage.size_mapRowsSame, b.size_buf, hbr] }
  else
  { shape := r
    buf := Storage.mapRowsSame (Shape.size r.dropLast) (r.getLast hr)
      (fun q hq => (⟨ta[q]'(by rw [size_rowBases (length_bcastRowStrides ha.1)]; exact hq),
        fun _ hl => by
          simp only [ta, getElem_rowBases (length_bcastRowStrides ha.1)]
          exact a.size_buf ▸ bcastPos_lt ha hr hq hl⟩ :
        RowBase a (r.getLast hr) sa))
      (fun p l hl y => f (Storage.get a.buf (bcastPos p.1 sa l) (p.2 l hl)) y)
      b.buf (by rw [b.size_buf, hbr, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, b.size_buf, hbr] }

/-- `zipWith`, without index computations when the shapes are equal, and row by row otherwise. -/
@[specialize] def zipWithImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray γ :=
  if hs : a.shape = b.shape then
    -- Fast path: no index computation.
    zipWithSameShape f a b hs
  else if hr : r = [] then
    zipWithSameShape f (a.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).1)
      (b.broadcastIfNeededImpl r (broadcastsTo_of_broadcastShapes h).2)
      (by rw [shape_broadcastIfNeededImpl, shape_broadcastIfNeededImpl])
  else
    -- Read the broadcast arguments row by row.
    zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1 (broadcastsTo_of_broadcastShapes h).2 hr

/-- `zipWithSame`, writing the result in place in the buffer of an argument that has the shape of
the result, when that buffer is not shared. -/
@[specialize] def zipWithSameImpl (f : α → α → α) (a b : NDArray α) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray α :=
  if hs : a.shape = b.shape then zipWithSameShapeSame f a b hs
  else if hr : r = [] then zipWithImpl f a b r h
  else if har : a.shape = r then
    zipWithIntoLeft f a b r har (broadcastsTo_of_broadcastShapes h).2 hr
  else if hbr : b.shape = r then
    zipWithIntoRight f a b r (broadcastsTo_of_broadcastShapes h).1 hbr hr
  else zipWithRows f a b r (broadcastsTo_of_broadcastShapes h).1 (broadcastsTo_of_broadcastShapes h).2 hr

end NDArray

end Numeric
