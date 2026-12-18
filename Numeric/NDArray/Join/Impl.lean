/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join.Defs
public import Numeric.ForLean.Fold
public import Numeric.NDArray.Broadcast
public import Numeric.Properties.NDArray.Broadcast
public import Numeric.NDArray.Reduce
public import Numeric.Properties.NDArray.Reduce
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# The code of the joins and rearrangements

The twins of the specifications of `Numeric.NDArray.Join`, which the `@[csimp]` theorems there
substitute in compiled code. `concatImpl` and `stackImpl` copy the rows of the inputs side by side
(`Storage.concatRows`); `selectImpl` and `flipImpl` are affine gathers (`gatherCert`); `tileImpl` is
an affine gather to a view of the result (`tileView`), reshaped; `repeatByImpl` is a gather along an
axis (`gatherAxis`), and `repeatImpl` computes its table once (`repeatTable`), as `repeatImpl?` does
for a single repetition without building lists (`repeatConstTable`); `rollSlabsImpl` copies
each slab as two contiguous blocks (`Storage.rollRows`), and `rollAxisByImpl`, `rollImpl` (one
`rollAxis` per axis, `rollFrom`) and `rollFlatImpl` (`rollFlatBy`) use it; `moveaxesPermImpl` sorts
with `List.mergeSort`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- The sources of a concatenation: each array of `as`, read as `P` rows of `len a` entries. -/
def rowSrcs (P : Nat) (len : NDArray α → Nat) :
    (as : List (NDArray α)) → (∀ a ∈ as, P * len a ≤ a.shape.size) → List (Storage.RowSrc α P)
  | [], _ => []
  | a :: as, h =>
    ⟨a.buf, len a, by rw [a.size_buf]; exact h a List.mem_cons_self⟩ ::
      rowSrcs P len as fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem map_len_rowSrcs (P : Nat) (len : NDArray α → Nat) :
    ∀ (as : List (NDArray α)) (h : ∀ a ∈ as, P * len a ≤ a.shape.size),
      (rowSrcs P len as h).map (·.len) = as.map len
  | [], _ => rfl
  | a :: as, h => by
    simp only [rowSrcs, List.map_cons]
    rw [map_len_rowSrcs P len as]

theorem concat_le {as : List (NDArray α)} {axis : Nat} (h : ConcatCompat (shapes as) axis) :
    ∀ a ∈ as, Shape.size (((shapes as).headD []).take axis) *
      (a.shape.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1))) ≤ a.shape.size := by
  intro a ha
  have he := h.eq_set (List.mem_map_of_mem (f := (·.shape)) ha)
  conv => rhs; rw [he]
  rw [size_set_of_lt h.axis_lt]
  exact Nat.le_refl _

theorem sum_map_mul_right (l : List (NDArray α)) (f : NDArray α → Nat) (B : Nat) :
    (l.map fun a => f a * B).sum = (l.map f).sum * B := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]

theorem concat_size {as : List (NDArray α)} {axis : Nat} (h : ConcatCompat (shapes as) axis) :
    Shape.size (((shapes as).headD []).take axis) *
      ((rowSrcs _ (fun a => a.shape.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)))
        as (concat_le h)).map (·.len)).sum = (concatShape (shapes as) axis).size := by
  rw [map_len_rowSrcs, sum_map_mul_right, concatShape, size_set_of_lt h.axis_lt]
  simp only [concatLengths, List.map_map]
  rfl

/-- The code of `concat`: each array is read as rows of the axes from `axis` on, which are copied
side by side (`Storage.concatRows`). -/
def concatImpl (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    NDArray α where
  shape := concatShape (shapes as) axis
  buf := Storage.concatRows (Shape.size (((shapes as).headD []).take axis))
    (rowSrcs _ (fun a => a.shape.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)))
      as (concat_le h))
  size_buf := by rw [Storage.size_concatRows, concat_size h]

theorem stack_le {as : List (NDArray α)} {s : Shape} (hs : ∀ a ∈ as, a.shape = s) (axis : Nat) :
    ∀ a ∈ as, Shape.size (s.take axis) * Shape.size (s.drop axis) ≤ a.shape.size := by
  intro a ha
  rw [hs a ha, ← size_append, List.take_append_drop]
  exact Nat.le_refl _

theorem sum_map_const (l : List (NDArray α)) (B : Nat) : (l.map fun _ => B).sum = l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem stack_size {as : List (NDArray α)} {s : Shape} (hs : ∀ a ∈ as, a.shape = s) {axis : Nat}
    (hax : axis ≤ s.length) :
    Shape.size (s.take axis) *
      ((rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis)).map (·.len)).sum =
        Shape.size (s.insertIdx axis as.length) := by
  rw [map_len_rowSrcs, sum_map_const, List.insertIdx_eq_take_append_cons_drop hax, size_append, size_cons]

/-- The code of `stack`: each array is read as rows of the axes from `axis` on, which are copied side
by side (`Storage.concatRows`). -/
def stackImpl (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s) (axis : Nat)
    (hax : axis ≤ s.length) : NDArray α where
  shape := s.insertIdx axis as.length
  buf := Storage.concatRows (Shape.size (s.take axis))
    (rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis))
  size_buf := by rw [Storage.size_concatRows, stack_size hs hax]

/-- The affine certificate of `select`: inserting the coordinate `k` at position `axis` adds
`k * cs[axis]` and leaves the other strides. -/
theorem dot_insertIdx {j : List Nat} {cs : List Int} {axis k : Nat} (hax : axis < cs.length)
    (hj : j.length + 1 = cs.length) :
    dot (j.insertIdx axis k) cs = (k : Int) * cs[axis] + dot j (cs.eraseIdx axis) := by
  have hl : (j.take axis).length = (cs.take axis).length := by simp; lia
  rw [List.insertIdx_eq_take_append_cons_drop (by lia), List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [← List.take_append_getElem_cons_drop cs hax]
  conv => rhs; rw [← List.take_append_drop axis j]
  rw [dot_append hl, dot_append hl, dot_cons_cons]
  lia

theorem length_eraseIdx_cstrides {s : Shape} {axis : Nat} :
    ((cstrides s).eraseIdx axis).length = (s.eraseIdx axis).length := by
  simp [List.length_eraseIdx]

/-- The code of `select`: an affine gather, computed row by row. -/
def selectImpl (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) : NDArray α :=
  a.gatherCert (a.shape.eraseIdx axis) (fun j => j.insertIdx axis k)
    (fun _ hj => select_inBounds hk hj) ((k : Int) * (cstrides a.shape)[axis]'(by
      rw [length_cstrides]; exact select_axis_lt hk))
    ((cstrides a.shape).eraseIdx axis) length_eraseIdx_cstrides fun j hj => by
      have hax := select_axis_lt hk
      rw [flatIndex_eq_dot, dot_insertIdx (by rw [length_cstrides]; exact hax)
        (by rw [hj.length_eq, length_cstrides, List.length_eraseIdx_of_lt hax]; lia)]

end NDArray

/-- The view of `tile`: the repetitions `rs` and the lengths `ns` of the axes of the padded input,
interleaved. Splitting each axis of length `n * r` of the result into the axes `r, n` keeps the
row-major order, and along the view the entries are an affine gather of the input. -/
@[expose] def tileView : Shape → Shape → Shape
  | r :: rs, n :: ns => r :: n :: tileView rs ns
  | _, _ => []

/-- The strides of the view of `tile`: `0` along the repetitions, the strides `cs` of the padded
input along its axes. -/
@[expose] def tileStrides : Shape → List Int → List Int
  | _ :: rs, c :: cs => 0 :: c :: tileStrides rs cs
  | _, _ => []

/-- The coordinates along the input axes of a multi-index of the view of `tile`. -/
@[expose] def tileViewSource : List Nat → List Nat
  | _ :: i :: js => i :: tileViewSource js
  | _ => []

theorem length_tileView : (rs ns : Shape) → rs.length = ns.length →
    (tileView rs ns).length = 2 * rs.length
  | [], [], _ => rfl
  | _ :: rs, _ :: ns, h => by
    simp only [tileView, List.length_cons, length_tileView rs ns (by simpa using h)]
    lia
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem length_tileStrides : (rs : Shape) → (cs : List Int) → rs.length = cs.length →
    (tileStrides rs cs).length = 2 * rs.length
  | [], [], _ => rfl
  | _ :: rs, _ :: cs, h => by
    simp only [tileStrides, List.length_cons, length_tileStrides rs cs (by simpa using h)]
    lia
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem inBounds_tileViewSource : {rs ns : Shape} → {j : List Nat} → rs.length = ns.length →
    InBounds j (tileView rs ns) → InBounds (tileViewSource j) ns
  | _ :: rs, _ :: ns, _ :: i :: js, hl, h =>
    ⟨h.2.1, inBounds_tileViewSource (rs := rs) (by simpa using hl) h.2.2⟩
  | [], [], [], _, _ => trivial
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [_], _, h => h.2.elim
  | [], [], _ :: _, _, h => h.elim

/-- The affine map of the view of `tile` reads the padded input at the coordinates along its axes. -/
theorem dot_tileStrides : {rs ns : Shape} → {j : List Nat} → {cs : List Int} →
    InBounds j (tileView rs ns) → dot j (tileStrides rs cs) = dot (tileViewSource j) cs
  | _ :: rs, _ :: ns, _ :: i :: js, _ :: cs, h => by
    simp only [tileStrides, tileViewSource, dot_cons_cons, Int.mul_zero, Int.zero_add]
    rw [dot_tileStrides (rs := rs) (ns := ns) h.2.2]
  | _ :: _, _ :: _, _ :: _ :: _, [], _ => by simp [tileStrides, tileViewSource]
  | [], _, [], _, _ => by simp [tileStrides, tileViewSource]
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, [], [], _, _ => by simp [tileViewSource]
  | _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [_], _, h => h.2.elim

theorem size_padLeft (s : Shape) (k : Nat) : (padLeft s k).size = s.size := by
  simp [padLeft, size_append, size_replicate_one]

theorem size_tileView : (rs ns : Shape) → rs.length = ns.length →
    size (tileView rs ns) = size (List.zipWith (· * ·) ns rs)
  | [], [], _ => rfl
  | r :: rs, n :: ns, h => by
    simp only [tileView, List.zipWith_cons_cons, size_cons, size_tileView rs ns (by simpa using h)]
    rw [← Nat.mul_assoc, Nat.mul_comm r n]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem tile_affineValid {α : Type u} [Storage α] (a : NDArray α) (reps : List Nat) :
    a.AffineValid (tileView (padLeft reps a.shape.length) (padLeft a.shape reps.length)) 0
      (tileStrides (padLeft reps a.shape.length) (cstrides (padLeft a.shape reps.length))) := by
  intro j hj
  rw [dot_tileStrides hj, ← flatIndex_eq_dot]
  have := flatIndex_lt (inBounds_tileViewSource (by simp; lia) hj)
  rw [size_padLeft] at this
  lia

namespace NDArray

variable {α : Type u} [Storage α]

/-- The code of `tile`: an affine gather to the view `tileView` of the result, computed row by row,
followed by a reshape. -/
def tileImpl (a : NDArray α) (reps : List Nat) : NDArray α :=
  (a.gatherAffine (tileView (padLeft reps a.shape.length) (padLeft a.shape reps.length)) 0
    (tileStrides (padLeft reps a.shape.length) (cstrides (padLeft a.shape reps.length)))
    (by rw [length_tileStrides _ _ (by simp; lia), length_tileView _ _ (by simp; lia)])
    (tile_affineValid a reps)).reshape (tileShape a.shape reps) (by
      rw [shape_gatherAffine, size_tileView _ _ (by simp; lia)]
      rfl)

end NDArray

/-- `repeatTable rs x acc`: `acc`, then `x` repeated `rs[0]` times, `x + 1` repeated `rs[1]` times,
and so on. -/
@[expose] def repeatTable : List Nat → Nat → Array Nat → Array Nat
  | [], _, acc => acc
  | r :: rs, x, acc => repeatTable rs (x + 1) (ufold r (fun _ _ acc => acc.push x) acc)

theorem repeatTable_eq : ∀ (rs : List Nat) (x : Nat) (acc : Array Nat),
    repeatTable rs x acc = acc ++ Array.ofFn (fun i : Fin rs.sum => x + (locate rs i).1)
  | [], x, acc => by simp [repeatTable]
  | r :: rs, x, acc => by
    rw [repeatTable, repeatTable_eq rs (x + 1), ufold_eq_fold, Nat.fold_push_eq_append_replicate, Array.append_assoc]
    congr 1
    apply Array.ext (by simp)
    intro i h₁ h₂
    simp only [Array.size_append, Array.size_replicate, Array.size_ofFn] at h₁
    rw [Array.getElem_ofFn]
    by_cases hi : i < r
    · rw [Array.getElem_append_left (by simpa using hi), Array.getElem_replicate]
      simp [locate, hi]
    · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      simp only [locate, hi, ↓reduceIte, Array.size_replicate]
      lia

theorem size_repeatTable (rs : List Nat) : (repeatTable rs 0 #[]).size = rs.sum := by
  simp [repeatTable_eq]

theorem getElem_repeatTable (rs : List Nat) (x : Nat) (acc : Array Nat) (i : Nat)
    (hi : i < (repeatTable rs x acc).size) :
    (repeatTable rs x acc)[i] = if h : i < acc.size then acc[i] else x + (locate rs (i - acc.size)).1 := by
  simp only [repeatTable_eq]
  split
  · rename_i h
    rw [Array.getElem_append_left h]
  · rename_i h
    rw [Array.getElem_append_right (by lia), Array.getElem_ofFn]

namespace NDArray

variable {α : Type u} [Storage α]

theorem repeatTable_lt {a : NDArray α} {axis : Nat} {repeats : List Nat}
    (h : repeats.length = a.shape.getD axis 0) (hk : axis < a.shape.length) :
    ∀ i (hi : i < (repeatTable repeats 0 #[]).size),
      (repeatTable repeats 0 #[])[i] < a.shape[axis]'hk := by
  intro i hi
  rw [getElem_repeatTable repeats 0 #[] i hi]
  have hlt := locate_fst_lt (ns := repeats) (i := i - 0) (by
    rw [size_repeatTable] at hi; simpa using hi)
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hlt
  simpa using hlt

/-- The code of `repeatBy`: a gather along the axis `k`, which copies the rows of the axes after
`k` as contiguous blocks. -/
def repeatByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) : NDArray α :=
  a.gatherAxis k hk [tab.size] (a.shape.set k tab.size) (by
      rw [List.set_eq_take_append_cons_drop]
      simp only [show k < a.shape.length from hk, ↓reduceIte]
      rfl)
    fun i hi => ⟨tab[i]'(by simpa using hi), htab i _⟩

/-- The code of `repeat`: `repeatBy`, with the source positions computed once, in a table. -/
def repeatImpl (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) : NDArray α :=
  if hk : axis < a.shape.length then a.repeatByImpl axis hk (repeatTable repeats 0 #[]) (repeatTable_lt h hk)
  else a

/-- The table of `repeat` for `r` repetitions of each of the `n` positions: position `i` comes from
position `i / r`. A loop of pushes: `Array.ofFn` would call a closure for each entry. -/
def repeatConstTable (n r : Nat) : Array Nat :=
  ufold (n * r) (fun i _ acc => acc.push (i / r)) (Array.emptyWithCapacity (n * r))

theorem repeatConstTable_eq (n r : Nat) :
    repeatConstTable n r = Array.ofFn fun i : Fin (n * r) => i.1 / r := by
  rw [repeatConstTable, ufold_eq_fold]
  exact (Storage.toArray_fold_push' (α := Nat) (n * r) (fun i _ => i / r) _).trans (by simp; rfl)

theorem repeatConstTable_lt {a : NDArray α} {axis : Nat} (hk : axis < a.shape.length) (r : Nat) :
    ∀ i (hi : i < (repeatConstTable (a.shape.getD axis 0) r).size),
      (repeatConstTable (a.shape.getD axis 0) r)[i] < a.shape[axis]'hk := by
  intro i hi
  simp only [repeatConstTable_eq, Array.size_ofFn] at hi
  simp only [repeatConstTable_eq, Array.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hi
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)

/-- The code of `repeat?`: a single repetition `r`, for every position, is `repeatBy` with the table
of `i / r` (`repeatConstTable`), without the lists of the repetitions; otherwise as `repeat?`. -/
def repeatImpl? (a : NDArray α) (repeats : List Int) (axis : Option Int) : Option (NDArray α) :=
  let bk : Option (NDArray α × Nat) := match axis with
    | none => some (a.flatten, 0)
    | some ax =>
      if a.ndim = 0 then (normalizeAxis 1 ax).map fun k => (a.flatten, k)
      else (normalizeAxis a.ndim ax).map fun k => (a, k)
  match bk with
  | none => none
  | some (b, k) =>
    match repeats with
    | [r] =>
      if r < 0 ∧ b.shape.getD k 0 ≠ 0 then none
      else if hk : k < b.shape.length then
        some (b.repeatByImpl k hk (repeatConstTable (b.shape.getD k 0) r.toNat)
          (repeatConstTable_lt hk r.toNat))
      else some b
    | repeats =>
      if repeats.any (· < 0) then none
      else if h : (repeats.map Int.toNat).length = b.shape.getD k 0 then
        some (b.repeatImpl k (repeats.map Int.toNat) h)
      else none

end NDArray

/-- The offset and the strides of the affine index map of `flip`, for the row-major strides `cs` of
the input: along a reversed axis of length `n`, the stride is negated and the offset gains
`(n - 1) * c`. -/
@[expose] def flipAffine : List Bool → Shape → List Int → Int × List Int
  | b :: m, n :: s, c :: cs =>
    if b then (((n - 1 : Nat) : Int) * c + (flipAffine m s cs).1, -c :: (flipAffine m s cs).2)
    else ((flipAffine m s cs).1, c :: (flipAffine m s cs).2)
  | _, _, cs => (0, cs)

theorem length_flipAffine : (m : List Bool) → (s : Shape) → (cs : List Int) →
    (flipAffine m s cs).2.length = cs.length
  | b :: m, n :: s, c :: cs => by
    unfold flipAffine
    split <;> simp [length_flipAffine m s cs]
  | [], _, _ => by simp [flipAffine]
  | _ :: _, [], _ => by simp [flipAffine]
  | _ :: _, _ :: _, [] => by simp [flipAffine]

/-- The affine certificate of `flip`. -/
theorem dot_flipIndex : {m : List Bool} → {s : Shape} → {i : List Nat} → {cs : List Int} →
    InBounds i s → cs.length = s.length →
    dot (flipIndex m s i) cs = (flipAffine m s cs).1 + dot i (flipAffine m s cs).2
  | b :: m, n :: s, i :: is, c :: cs, h, hl => by
    have ih := dot_flipIndex (m := m) (cs := cs) h.2 (by simpa using hl)
    have hi := h.1
    unfold flipAffine flipIndex
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, dot_cons_cons, ih]
      lia
    · simp only [↓reduceIte, dot_cons_cons, ih]
      have e : ((n - 1 - i : Nat) : Int) = ((n - 1 : Nat) : Int) - i := by lia
      rw [e, Int.sub_mul, Int.mul_neg]
      lia
  | [], _, _, _, _, _ => by simp [flipIndex, flipAffine]
  | _ :: _, [], [], _, _, _ => by simp [flipIndex, flipAffine]
  | _ :: _, [], _ :: _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, hl => by simp at hl

namespace NDArray

variable {α : Type u} [Storage α]

/-- The code of `flip`: an affine gather, with negative strides along the reversed axes, computed
row by row. -/
def flipImpl (a : NDArray α) (m : List Bool) : NDArray α :=
  a.gatherCert a.shape (flipIndex m a.shape) (fun _ hj => inBounds_flipIndex hj)
    (flipAffine m a.shape (cstrides a.shape)).1 (flipAffine m a.shape (cstrides a.shape)).2
    (by rw [length_flipAffine, length_cstrides]) fun _ hj => by
      rw [flatIndex_eq_dot]
      exact dot_flipIndex hj (length_cstrides _)

end NDArray

/-- The shift `t mod n`, in `0, …, n - 1` for `n > 0`. -/
@[expose] def rollShift (n : Nat) (t : Int) : Nat := (t % (n : Int)).toNat

theorem rollShift_lt {n : Nat} (hn : 0 < n) (t : Int) : rollShift n t < n := by
  have h1 := Int.emod_nonneg t (by lia : (n : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos t (by lia : (0 : Int) < n)
  unfold rollShift
  lia

namespace Storage

variable {α : Type u} [Storage α]

/-- The `P` rows of `L` entries of `src`, each rolled by `s ≤ L` positions: row `p` is the last `s`
entries of row `p` of `src`, then its first `L - s` entries, copied as two contiguous blocks. -/
@[inline] def rollRows (src : Buf α) (P L s : Nat) (h : P * L ≤ size src) (hs : s ≤ L) : Buf α :=
  ufold P (fun p hp acc =>
    let base := p * L
    appendSlice (appendSlice acc src (base + (L - s)) s (Nat.mul_add_add_le_of_mul_le h hp (by lia))) src base (L - s)
      (by have := Nat.mul_add_add_le_of_mul_le (o := 0) (len := L) h hp (by lia); lia))
    (empty (P * L))

theorem toArray_rollRows (src : Buf α) (P L s : Nat) (h : P * L ≤ size src) (hs : s ≤ L) :
    toArray (rollRows src P L s h hs) = Array.ofFn (fun k : Fin (P * L) =>
      (toArray src)[k / L * L + rollNat s L (k % L)]'(by
        rw [← size_eq]
        have h1 := Nat.div_lt_of_lt_mul' k.isLt
        have h2 := Nat.mod_lt_of_lt_mul k.isLt
        have := Nat.mul_add_add_le_of_mul_le (o := rollNat s L (k % L)) (len := 1) h h1 (by
          unfold rollNat; split <;> lia)
        lia)) := by
  simp only [rollRows, ufold_eq_fold]
  rw [toArray_fold_chunks (K := L) P _ (fun p hp m hm => (toArray src)[p * L + rollNat s L m]'(by
      rw [← size_eq]
      have := Nat.mul_add_add_le_of_mul_le (o := rollNat s L m) (len := 1) h hp (by unfold rollNat; split <;> lia)
      lia))]
  · simp
  · intro p hp acc
    rw [toArray_appendSlice, toArray_appendSlice, Array.append_assoc]
    congr 1
    apply Array.ext (by simp; lia)
    intro m h₁ h₂
    simp only [Array.getElem_ofFn]
    by_cases hm : m < s
    · rw [Array.getElem_append_left (by simpa using hm), Array.getElem_ofFn]
      simp only [rollNat, hm, ↓reduceIte]
      congr 1
      lia
    · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      simp only [rollNat, hm, ↓reduceIte, Array.size_ofFn]

theorem size_rollRows (src : Buf α) (P L s : Nat) (h : P * L ≤ size src) (hs : s ≤ L) :
    size (rollRows src P L s h hs) = P * L := by
  rw [size_eq, toArray_rollRows, Array.size_ofFn]

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- The code of `rollSlabs`: each slab is copied as two contiguous blocks (`Storage.rollRows`). -/
def rollSlabsImpl (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L) :
    NDArray α where
  shape := a.shape
  buf := Storage.rollRows a.buf P L s (by rw [a.size_buf, h]; exact Nat.le_refl _) hs
  size_buf := by rw [Storage.size_rollRows, h]

/-- The code of `rollAxisBy`: each slab of the axes from `k` on is rolled by `s` times the number of
entries of the axes after `k`, as two contiguous blocks. -/
def rollAxisByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) : NDArray α :=
  a.rollSlabsImpl (Shape.size (a.shape.take k)) (n * Shape.size (a.shape.drop (k + 1)))
    (s * Shape.size (a.shape.drop (k + 1))) (by rw [hn, size_take_mul_drop hk])
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hs))

/-- Shifts the entries along the axis `k` by `t` positions, cyclically: the entry at `j` is the
entry of `a` at `j` with its coordinate `i` along `k` replaced by `(i - t) mod n`. Returns `a` itself
when the shift is a multiple of the length `n` of the axis. -/
def rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) : NDArray α :=
  let n := a.shape[k]'hk
  let s := rollShift n t
  if h : 0 < n ∧ s ≠ 0 then a.rollAxisByImpl k hk n s rfl (rollShift_lt h.1 t) else a

/-- Rolls the axes `k, k + 1, …` of `a` by the shifts `ts`, one axis after the other. -/
def rollFrom (a : NDArray α) : List Int → Nat → NDArray α
  | [], _ => a
  | t :: ts, k =>
    let b := a.rollFrom ts (k + 1)
    if hk : k < b.shape.length then b.rollAxis k hk t else b

/-- The code of `roll`: each axis with a nonzero shift is rolled in one pass (`rollFrom`), which
copies the rows of the axes after it as contiguous blocks. -/
def rollImpl (a : NDArray α) (shifts : List Int) : NDArray α :=
  a.rollFrom shifts 0

/-- Shifts the `n` entries of `a` by `s < n` positions in row-major order, cyclically: the entry at
row-major position `i` is the entry of `a` at `rollNat s n i`. -/
def rollFlatBy (a : NDArray α) (n s : Nat) (hn : n = a.shape.size) (hs : s < n) : NDArray α :=
  a.rollSlabsImpl 1 n s (by rw [Nat.one_mul, hn]) (Nat.le_of_lt hs)

/-- The code of `rollFlat`: two contiguous blocks are copied. -/
def rollFlatImpl (a : NDArray α) (t : Int) : NDArray α :=
  let n := a.shape.size
  if h : 0 < n then a.rollFlatBy n (rollShift n t) rfl (rollShift_lt h t) else a

/-- The code of `moveaxesPerm`: the same, sorted with `List.mergeSort`. -/
def moveaxesPermImpl (n : Nat) (src dst : List Nat) : List Nat :=
  ((dst.zip src).mergeSort fun p q => p.1 ≤ q.1).foldl (fun order p => order.insertIdx p.1 p.2)
    ((List.range n).filter (· ∉ src))

end NDArray

end Numeric
