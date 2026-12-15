/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.NDArray.Reduce
public import Numeric.Spec.NDArray.Reduce
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce

/-!
# Joining and rearranging arrays

The array API's `concat`, `stack`, `unstack`, `tile` and `repeat`, and the manipulation functions
`squeeze`, `flip`, `roll` and `moveaxis`.

Each operation that takes its axes as natural numbers comes with the hypotheses that make it valid,
a `shape_*` theorem and a `getElem_*` theorem: the entry of the result at `j` is an entry of an input
at an explicit multi-index. The `?` versions take axes as in the array API (possibly negative, or
`none`), check the arguments as NumPy does and return `none` where NumPy raises an error; a theorem
`op?_eq` says that they return the proof-carrying operation on valid arguments. The `!` versions
panic where NumPy raises.

Positions along a concatenated axis are found with `locate`: position `i` of the concatenation of
pieces of lengths `ns` is position `(locate ns i).2` of piece `(locate ns i).1` (`locate_spec`).
-/

public section

universe u

namespace Numeric

open Shape

/-- The value of `x`, or a panic with the message `msg` if it is `none`: the `!` versions of the
operations. -/
@[expose, inline] def getOrPanic {β : Type u} [Inhabited β] (x : Option β) (msg : String) : β :=
  match x with
  | some b => b
  | none => panic! msg

/-! ### Multi-indices -/

theorem InBounds.getD_lt {i : List Nat} {s : Shape} (h : InBounds i s) {k : Nat} (hk : k < s.length) :
    i.getD k 0 < s[k] := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  exact h.getElem_lt k (by lia)

/-- Inserting a coordinate below the length `s[k]` into a multi-index of `s.eraseIdx k` gives a
multi-index of `s`. -/
theorem InBounds.insertIdx_of_eraseIdx : {s : Shape} → {i : List Nat} → {k x : Nat} →
    InBounds i (s.eraseIdx k) → (hk : k < s.length) → x < s[k] → InBounds (i.insertIdx k x) s
  | _ :: _, _, 0, _, h, _, hx => by simpa using ⟨hx, h⟩
  | _ :: _, a :: i, k + 1, _, h, hk, hx => by
    simp only [List.eraseIdx_cons_succ, inBounds_cons_cons] at h
    simpa using ⟨h.1, InBounds.insertIdx_of_eraseIdx h.2 (by simpa using hk) (by simpa using hx)⟩
  | _ :: s, [], k + 1, _, h, _, _ => by simp at h
  | [], _, _, _, _, hk, _ => by simp at hk

theorem InBounds.insertIdx : {i : List Nat} → {s : Shape} → InBounds i s → {k x n : Nat} → x < n →
    k ≤ s.length → InBounds (i.insertIdx k x) (s.insertIdx k n)
  | _, _, h, 0, _, _, hx, _ => by simpa using ⟨hx, h⟩
  | a :: i, m :: s, h, k + 1, _, _, hx, hk => by
    simpa using ⟨h.1, InBounds.insertIdx h.2 hx (by simpa using hk)⟩
  | [], [], _, _ + 1, _, _, _, hk => by simp at hk
  | [], _ :: _, h, _ + 1, _, _, _, _ => h.elim
  | _ :: _, [], h, _ + 1, _, _, _, _ => h.elim

/-- The number of entries of `s` with the length of axis `k` replaced by `n`. -/
theorem size_set_of_lt {s : Shape} {k n : Nat} (hk : k < s.length) :
    size (s.set k n) = size (s.take k) * (n * size (s.drop (k + 1))) := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [hk, ↓reduceIte]
  rw [size_append, size_cons]

/-! ### Locating a position in a concatenation -/

/-- `locate ns i`: position `i` of the concatenation of pieces of lengths `ns` is position
`(locate ns i).2` of the piece `(locate ns i).1` (see `locate_spec`). -/
@[expose] def locate : List Nat → Nat → Nat × Nat
  | [], i => (0, i)
  | n :: ns, i => if i < n then (0, i) else ((locate ns (i - n)).1 + 1, (locate ns (i - n)).2)

theorem locate_fst_lt : {ns : List Nat} → {i : Nat} → i < ns.sum → (locate ns i).1 < ns.length
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    unfold locate
    split
    · simp
    · simp only [List.length_cons, Nat.add_lt_add_iff_right]
      exact locate_fst_lt (by simp at h; lia)

theorem locate_snd_lt : {ns : List Nat} → {i : Nat} → (h : i < ns.sum) →
    (locate ns i).2 < ns[(locate ns i).1]'(locate_fst_lt h)
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    have h' : i - n < ns.sum ∨ i < n := by simp at h; lia
    by_cases hi : i < n
    · simp [locate, hi]
    · simp only [locate, hi, ↓reduceIte, List.getElem_cons_succ]
      exact locate_snd_lt (by lia)

/-! ### Concatenation -/

/-- The shapes `shapes` can be concatenated along `axis`: there is at least one, the first one has
more than `axis` axes, and all of them agree with the first one outside `axis`. -/
@[expose] def ConcatCompat : List Shape → Nat → Prop
  | [], _ => False
  | s :: rest, axis => axis < s.length ∧ ∀ t ∈ rest, t.set axis 0 = s.set axis 0

instance : (shapes : List Shape) → (axis : Nat) → Decidable (ConcatCompat shapes axis)
  | [], _ => isFalse nofun
  | _ :: _, _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The lengths along `axis` of the shapes `shapes`. -/
@[expose] def concatLengths (shapes : List Shape) (axis : Nat) : List Nat := shapes.map (·.getD axis 0)

/-- The shape of the concatenation along `axis` of arrays of shapes `shapes`. -/
@[expose] def concatShape (shapes : List Shape) (axis : Nat) : Shape :=
  (shapes.headD []).set axis (concatLengths shapes axis).sum

@[simp] theorem length_concatLengths (shapes : List Shape) (axis : Nat) :
    (concatLengths shapes axis).length = shapes.length := by
  simp [concatLengths]

theorem ConcatCompat.axis_lt {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis) :
    axis < (shapes.headD []).length := by
  cases shapes with
  | nil => exact h.elim
  | cons s rest => exact h.1

/-- Each shape of a concatenation is the first one with its own length along the axis. -/
theorem ConcatCompat.eq_set {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {t : Shape} (ht : t ∈ shapes) : t = (shapes.headD []).set axis (t.getD axis 0) := by
  cases shapes with
  | nil => exact h.elim
  | cons s rest =>
    simp only [List.headD_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1, Option.getD_some,
        List.set_getElem_self]
    · have he := h.2 t ht
      have hl : t.length = s.length := by
        have := congrArg List.length he
        simpa using this
      have hax : axis < t.length := hl ▸ h.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax, Option.getD_some]
      calc t = (t.set axis 0).set axis t[axis] := by rw [List.set_set, List.set_getElem_self]
        _ = s.set axis t[axis] := by rw [he, List.set_set]

theorem ConcatCompat.getD_lt {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {j : List Nat} (hj : InBounds j (concatShape shapes axis)) :
    j.getD axis 0 < (concatLengths shapes axis).sum := by
  have hax := h.axis_lt
  have := hj.getD_lt (k := axis) (by simpa [concatShape] using hax)
  simpa [concatShape] using this

theorem ConcatCompat.locate_fst_lt {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {j : List Nat} (hj : InBounds j (concatShape shapes axis)) :
    (locate (concatLengths shapes axis) (j.getD axis 0)).1 < shapes.length := by
  have := Numeric.locate_fst_lt (h.getD_lt hj)
  simpa using this

theorem ConcatCompat.inBounds {shapes : List Shape} {axis : Nat} (h : ConcatCompat shapes axis)
    {j : List Nat} (hj : InBounds j (concatShape shapes axis)) :
    InBounds (j.set axis (locate (concatLengths shapes axis) (j.getD axis 0)).2)
      (shapes[(locate (concatLengths shapes axis) (j.getD axis 0)).1]'(h.locate_fst_lt hj)) := by
  rw [h.eq_set (List.getElem_mem (h.locate_fst_lt hj))]
  apply hj.set_set
  have := locate_snd_lt (h.getD_lt hj)
  simpa [concatLengths] using this

namespace NDArray

variable {α : Type u} [Storage α]

/-- The shapes of a list of arrays. -/
abbrev shapes (as : List (NDArray α)) : List Shape := as.map (·.shape)

theorem concat_locate_lt {as : List (NDArray α)} {axis : Nat}
    (h : ConcatCompat (shapes as) axis) {j : List Nat} (hj : InBounds j (concatShape (shapes as) axis)) :
    (locate (concatLengths (shapes as) axis) (j.getD axis 0)).1 < as.length := by
  simpa using h.locate_fst_lt hj

theorem concat_inBounds {as : List (NDArray α)} {axis : Nat}
    (h : ConcatCompat (shapes as) axis) {j : List Nat} (hj : InBounds j (concatShape (shapes as) axis)) :
    InBounds (j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2)
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h hj)).shape := by
  simpa using h.inBounds hj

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

/-- Concatenates the arrays `as` along `axis`. Position `i` along `axis` of the result is position
`(locate ns i).2` of the array `(locate ns i).1`, where `ns` lists the lengths of the arrays along
`axis`. Each array is read as rows of the axes from `axis` on, which are copied side by side. -/
def concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) : NDArray α where
  shape := concatShape (shapes as) axis
  buf := Storage.concatRows (Shape.size (((shapes as).headD []).take axis))
    (rowSrcs _ (fun a => a.shape.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)))
      as (concat_le h))
  size_buf := by rw [Storage.size_concatRows, concat_size h]

theorem concatCompat_flatten {as : List (NDArray α)} (h : as ≠ []) :
    ConcatCompat (shapes (as.map flatten)) 0 := by
  cases as with
  | nil => exact absurd rfl h
  | cons a rest =>
    refine ⟨by simp [flatten], fun t ht => ?_⟩
    simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
    obtain ⟨b, -, rfl⟩ := ht
    simp [flatten]

/-- Concatenates the flattened arrays `as`, as the array API's `concat` with `axis=None`. -/
def concatFlat (as : List (NDArray α)) (h : as ≠ []) : NDArray α :=
  concat (as.map flatten) 0 (concatCompat_flatten h)

/-- Concatenation as in the array API: along `axis`, possibly negative, or of the flattened arrays
if `axis` is `none`. Returns `none` where NumPy raises: for an empty list, for 0-dimensional arrays
with an axis, for an axis out of range and for shapes that disagree outside `axis`. -/
def concat? (as : List (NDArray α)) (axis : Option Int) : Option (NDArray α) :=
  match as with
  | [] => none
  | a :: rest =>
    match axis with
    | none => some (concatFlat (a :: rest) (List.cons_ne_nil a rest))
    | some ax =>
      match normalizeAxis a.ndim ax with
      | none => none
      | some k => if h : ConcatCompat (shapes (a :: rest)) k then some (concat _ k h) else none

/-- Concatenation as in the array API. Panics where NumPy raises. -/
def concat! (as : List (NDArray α)) (axis : Option Int := some 0) : NDArray α :=
  getOrPanic (concat? as axis) "concat: invalid arrays or axis"

/-! ### Stacking -/

theorem stack_getD_lt {s : Shape} {axis n : Nat} (hax : axis ≤ s.length) {j : List Nat}
    (hj : InBounds j (s.insertIdx axis n)) : j.getD axis 0 < n := by
  have hl : axis < (s.insertIdx axis n).length := by
    rw [List.length_insertIdx_of_le_length hax]; lia
  have := hj.getD_lt hl
  simpa using this

theorem stack_inBounds {s : Shape} {axis n : Nat} {j : List Nat}
    (hj : InBounds j (s.insertIdx axis n)) : InBounds (j.eraseIdx axis) s := by
  have := hj.eraseIdx axis
  rwa [List.eraseIdx_insertIdx_self] at this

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
  rw [map_len_rowSrcs, sum_map_const, insertIdx_eq_take_cons_drop hax, size_append, size_cons]

/-- Stacks the arrays `as`, all of shape `s`, along a new axis at position `axis`: the result at `j`
is the entry of the array `j[axis]` at `j` without its coordinate `axis`. Each array is read as rows
of the axes from `axis` on, which are copied side by side. -/
def stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s) (axis : Nat)
    (hax : axis ≤ s.length) : NDArray α where
  shape := s.insertIdx axis as.length
  buf := Storage.concatRows (Shape.size (s.take axis))
    (rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis))
  size_buf := by rw [Storage.size_concatRows, stack_size hs hax]

theorem stack_axis_le {a : NDArray α} {axis : Int} {k : Nat}
    (hk : normalizeAxis (a.ndim + 1) axis = some k) : k ≤ a.shape.length := by
  have := normalizeAxis_lt hk
  simp only [ndim] at this
  lia

/-- Stacking as in the array API: along a new axis `axis`, possibly negative, counted in the result.
Returns `none` where NumPy raises: for an empty list, arrays of different shapes or an axis out of
range. -/
def stack? (as : List (NDArray α)) (axis : Int) : Option (NDArray α) :=
  match as with
  | [] => none
  | a :: rest =>
    if hs : ∀ b ∈ a :: rest, b.shape = a.shape then
      match hk : normalizeAxis (a.ndim + 1) axis with
      | none => none
      | some k => some (stack (a :: rest) a.shape hs k (stack_axis_le hk))
    else none

/-- Stacking as in the array API. Panics where NumPy raises. -/
def stack! (as : List (NDArray α)) (axis : Int := 0) : NDArray α :=
  getOrPanic (stack? as axis) "stack: invalid arrays or axis"

/-! ### Selecting along an axis, and unstacking -/

theorem select_inBounds {s : Shape} {axis k : Nat} (hk : k < s.getD axis 0) {j : List Nat}
    (hj : InBounds j (s.eraseIdx axis)) : InBounds (j.insertIdx axis k) s := by
  have hax : axis < s.length := by
    refine Classical.byContradiction fun h => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)] at hk
    simp at hk
  refine hj.insertIdx_of_eraseIdx hax ?_
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hax] using hk

theorem select_axis_lt {s : Shape} {axis k : Nat} (hk : k < s.getD axis 0) : axis < s.length := by
  refine Classical.byContradiction fun h => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia)] at hk
  simp at hk

theorem select_lt {s : Shape} {axis k : Nat} (hk : k < s.getD axis 0) :
    k < s[axis]'(select_axis_lt hk) := by
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (select_axis_lt hk),
    Option.getD_some] at hk

/-- The affine certificate of `select`: inserting the coordinate `k` at position `axis` adds
`k * cs[axis]` and leaves the other strides. -/
theorem dot_insertIdx {j : List Nat} {cs : List Int} {axis k : Nat} (hax : axis < cs.length)
    (hj : j.length + 1 = cs.length) :
    dot (j.insertIdx axis k) cs = (k : Int) * cs[axis] + dot j (cs.eraseIdx axis) := by
  have hl : (j.take axis).length = (cs.take axis).length := by simp; lia
  rw [insertIdx_eq_take_cons_drop (by lia), List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [← take_append_getElem_cons_drop cs hax]
  conv => rhs; rw [← List.take_append_drop axis j]
  rw [dot_append hl, dot_append hl, dot_cons_cons]
  lia

theorem length_eraseIdx_cstrides {s : Shape} {axis : Nat} :
    ((cstrides s).eraseIdx axis).length = (s.eraseIdx axis).length := by
  simp [List.length_eraseIdx]

/-- The subarray at position `k` along `axis`, `a[:, …, :, k]`: the entry at `j` is the entry of
`a` at `j` with `k` inserted at position `axis`. This is an affine gather, computed row by row. -/
def select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) : NDArray α :=
  a.gatherCert (a.shape.eraseIdx axis) (fun j => j.insertIdx axis k)
    (fun _ hj => select_inBounds hk hj) ((k : Int) * (cstrides a.shape)[axis]'(by
      rw [length_cstrides]; exact select_axis_lt hk))
    ((cstrides a.shape).eraseIdx axis) length_eraseIdx_cstrides fun j hj => by
      have hax := select_axis_lt hk
      rw [flatIndex_eq_dot, dot_insertIdx (by rw [length_cstrides]; exact hax)
        (by rw [hj.length_eq, length_cstrides, List.length_eraseIdx_of_lt hax]; lia)]

/-- Splits `a` along `axis` into the list of its subarrays `a.select axis k`, as the array API's
`unstack`. -/
def unstack (a : NDArray α) (axis : Nat) : List (NDArray α) :=
  List.ofFn fun k : Fin (a.shape.getD axis 0) => a.select axis k k.2

/-- `unstack` as in the array API, with a possibly negative axis. Returns `none` for an axis out of
range, in particular for 0-dimensional arrays, as NumPy. -/
def unstack? (a : NDArray α) (axis : Int) : Option (List (NDArray α)) :=
  (normalizeAxis a.ndim axis).map a.unstack

/-- `unstack` as in the array API. Panics where NumPy raises. -/
def unstack! (a : NDArray α) (axis : Int := 0) : List (NDArray α) :=
  getOrPanic (a.unstack? axis) "unstack: axis out of range"

end NDArray

/-! ### Tiling -/

/-- The shape of `tile`: the shape and the repetitions, padded on the left with `1`s to the same
length, multiplied axis by axis. -/
@[expose] def tileShape (s : Shape) (reps : List Nat) : Shape :=
  List.zipWith (· * ·) (padLeft s reps.length) (padLeft reps s.length)

/-- The multi-index of the input of `tile` at the multi-index `j` of the result: each coordinate
modulo the length of its axis, without the coordinates of the axes added by the padding. -/
@[expose] def tileSource (s : Shape) (reps : List Nat) (j : List Nat) : List Nat :=
  (List.zipWith (· % ·) j (padLeft s reps.length)).drop (reps.length - s.length)

theorem inBounds_zipWith_mod : {j : List Nat} → {s t : Shape} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) → InBounds (List.zipWith (· % ·) j s) s
  | [], [], [], _, _ => trivial
  | a :: j, n :: s, m :: t, hl, h => by
    simp only [List.zipWith_cons_cons, inBounds_cons_cons] at h ⊢
    refine ⟨Nat.mod_lt _ ?_, inBounds_zipWith_mod (by simpa using hl) h.2⟩
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at h
  | [], _ :: _, _ :: _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

theorem inBounds_tileSource {s : Shape} {reps : List Nat} {j : List Nat}
    (hj : InBounds j (tileShape s reps)) : InBounds (tileSource s reps j) s := by
  have h := inBounds_zipWith_mod (by simp; lia) hj
  have := h.drop (reps.length - s.length)
  simpa [padLeft, tileSource] using this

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

theorem size_replicate_one (k : Nat) : size (List.replicate k 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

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

/-- Repeats `a` `reps[k]` times along each axis `k`, as NumPy's `tile`: the shape of `a` and `reps`
are first padded on the left with `1`s to the same length. This is an affine gather to the view
`tileView` of the result, computed row by row, followed by a reshape. -/
def tile (a : NDArray α) (reps : List Nat) : NDArray α :=
  (a.gatherAffine (tileView (padLeft reps a.shape.length) (padLeft a.shape reps.length)) 0
    (tileStrides (padLeft reps a.shape.length) (cstrides (padLeft a.shape reps.length)))
    (by rw [length_tileStrides _ _ (by simp; lia), length_tileView _ _ (by simp; lia)])
    (tile_affineValid a reps)).reshape (tileShape a.shape reps) (by
      rw [shape_gatherAffine, size_tileView _ _ (by simp; lia)]
      rfl)

/-- `tile` with repetitions given as integers, as NumPy. Returns `none` where NumPy raises: for a
negative repetition along an axis of nonzero length, or of an array with entries. NumPy accepts
negative repetitions along axes of length `0` of empty arrays, which then give `0` as `0`
repetitions do. -/
def tile? (a : NDArray α) (reps : List Int) : Option (NDArray α) :=
  -- The axes of the padded shape, each with whether its repetition is negative.
  let axes := List.zip (padLeft a.shape reps.length)
    (List.replicate (a.shape.length - reps.length) false ++ reps.map fun k => decide (k < 0))
  if axes.any fun (n, neg) => neg && (n != 0 || a.shape.size != 0) then none
  else some (a.tile (reps.map Int.toNat))

/-- `tile` with integer repetitions, as NumPy. Panics where NumPy raises. -/
def tile! (a : NDArray α) (reps : List Int) : NDArray α :=
  getOrPanic (a.tile? reps) "tile: negative repetitions"

end NDArray

/-! ### Repeating entries -/

/-- `repeatTable rs x acc`: `acc`, then `x` repeated `rs[0]` times, `x + 1` repeated `rs[1]` times,
and so on. -/
@[expose] def repeatTable : List Nat → Nat → Array Nat → Array Nat
  | [], _, acc => acc
  | r :: rs, x, acc => repeatTable rs (x + 1) (ufold r (fun _ _ acc => acc.push x) acc)

theorem fold_push_const (x : Nat) : ∀ (r : Nat) (acc : Array Nat),
    Nat.fold r (fun _ _ acc => acc.push x) acc = acc ++ Array.replicate r x
  | 0, acc => by simp
  | r + 1, acc => by
    rw [Nat.fold_succ, fold_push_const x r acc, Array.replicate_succ, Array.append_push]

theorem repeatTable_eq : ∀ (rs : List Nat) (x : Nat) (acc : Array Nat),
    repeatTable rs x acc = acc ++ Array.ofFn (fun i : Fin rs.sum => x + (locate rs i).1)
  | [], x, acc => by simp [repeatTable]
  | r :: rs, x, acc => by
    rw [repeatTable, repeatTable_eq rs (x + 1), ufold_eq_fold, fold_push_const, Array.append_assoc]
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

theorem repeat_inBounds {s : Shape} {axis : Nat} {repeats : List Nat}
    (h : repeats.length = s.getD axis 0) {j : List Nat} (hj : InBounds j (s.set axis repeats.sum)) :
    InBounds (j.set axis (locate repeats (j.getD axis 0)).1) s := by
  by_cases hax : axis < s.length
  · have hlt : j.getD axis 0 < repeats.sum := by
      have := hj.getD_lt (k := axis) (by simpa using hax)
      simpa using this
    have := hj.set_set (n := s[axis]) (x := (locate repeats (j.getD axis 0)).1)
      (by have := locate_fst_lt hlt; rw [h] at this; simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hax] using this)
    rwa [List.set_getElem_self] at this
  · have h1 : s.set axis repeats.sum = s := List.set_eq_of_length_le (by lia)
    rw [h1] at hj
    rwa [List.set_eq_of_length_le (by rw [hj.length_eq]; lia)]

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

/-- Repeats each position along the axis `k` of `a` as the table `tab` says: position `i` along `k`
of the result is position `tab[i]` of `a`. -/
def repeatBy (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) : NDArray α :=
  a.gatherAxis k hk [tab.size] (a.shape.set k tab.size) (by
      rw [List.set_eq_take_append_cons_drop]
      simp only [show k < a.shape.length from hk, ↓reduceIte]
      rfl)
    fun i hi => ⟨tab[i]'(by simpa using hi), htab i _⟩

/-- Repeats each position `k` along `axis` `repeats[k]` times, as the array API's `repeat`: position
`i` along `axis` of the result is position `(locate repeats i).1` of `a`. The source positions are
computed once, in a table. -/
def «repeat» (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) : NDArray α :=
  if hk : axis < a.shape.length then a.repeatBy axis hk (repeatTable repeats 0 #[]) (repeatTable_lt h hk)
  else a

/-- `repeat` as in the array API: `repeats` has one entry per position along `axis`, or a single
entry used for all of them; with `axis = none`, `a` is flattened first. As NumPy, a 0-dimensional
array accepts the axes `0` and `-1`, and is then flattened. Returns `none` where NumPy raises: a
negative repetition (after broadcasting a single one), a list of repetitions of the wrong length or
an axis out of range. -/
def repeat? (a : NDArray α) (repeats : List Int) (axis : Option Int) : Option (NDArray α) :=
  let bk : Option (NDArray α × Nat) := match axis with
    | none => some (a.flatten, 0)
    | some ax =>
      if a.ndim = 0 then (normalizeAxis 1 ax).map fun k => (a.flatten, k)
      else (normalizeAxis a.ndim ax).map fun k => (a, k)
  match bk with
  | none => none
  | some (b, k) =>
    let n := b.shape.getD k 0
    -- A single repetition is broadcast first: NumPy checks the signs after broadcasting.
    let reps := if repeats.length = 1 then List.replicate n (repeats.headD 0) else repeats
    if reps.any (· < 0) then none
    else if h : (reps.map Int.toNat).length = b.shape.getD k 0 then
      some (b.repeat k (reps.map Int.toNat) h)
    else none

/-- `repeat` as in the array API. Panics where NumPy raises. -/
def repeat! (a : NDArray α) (repeats : List Int) (axis : Option Int := none) : NDArray α :=
  getOrPanic (a.repeat? repeats axis) "repeat: invalid repetitions or axis"

end NDArray

/-! ### Removing axes of length one -/

theorem size_keptShape : {m : List Bool} → {s : Shape} → m.length = s.length →
    (∀ n ∈ reducedShape m s, n = 1) → size (keptShape m s) = size s
  | false :: m, n :: s, hl, h => by
    simp only [keptShape, size_cons]
    rw [size_keptShape (m := m) (s := s) (by simpa using hl) (by simpa [reducedShape] using h)]
  | true :: m, n :: s, hl, h => by
    simp only [keptShape, size_cons]
    have h' : ∀ k ∈ reducedShape m s, k = 1 := fun k hk => h k (by simp [reducedShape, hk])
    rw [size_keptShape (by simpa using hl) h', h n (by simp [reducedShape]), Nat.one_mul]
  | [], [], _, _ => by simp [keptShape]
  | _ :: _, [], hl, _ => by simp at hl
  | [], _ :: _, hl, _ => by simp at hl

theorem squeeze_inBounds {m : List Bool} {s : Shape} (hm : m.length = s.length)
    (h1 : ∀ n ∈ reducedShape m s, n = 1) {j : List Nat} (hj : InBounds j (keptShape m s)) :
    InBounds (interleave m j (List.replicate (reducedShape m s).length 0)) s := by
  refine inBounds_interleave hm hj ?_
  have : reducedShape m s = List.replicate (reducedShape m s).length 1 :=
    List.eq_replicate_iff.2 ⟨rfl, h1⟩
  conv => rhs; rw [this]
  exact inBounds_replicate_zero _ (by decide)

namespace NDArray

variable {α : Type u} [Storage α]

/-- Removes the axes where the mask `m` is `true`, which must have length `1`. The entry at `j` is
the entry of `a` at `j` with `0`s inserted at the removed axes. The entries keep their row-major
order: this is a reshape, which copies nothing. -/
def squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) : NDArray α :=
  a.reshape (keptShape m a.shape) (size_keptShape hm h1)

/-- `squeeze` as in NumPy: removes the axes `axis`, possibly negative, or all axes of length `1` if
`axis` is `none`. Returns `none` where NumPy raises: an axis out of range or repeated, or of length
other than `1`. -/
def squeeze? (a : NDArray α) (axis : Option (List Int)) : Option (NDArray α) :=
  let mask : Option (List Bool) := match axis with
    | none => some (a.shape.map (· == 1))
    | some axes => axisMask a.ndim (some axes)
  match hmask : mask with
  | none => none
  | some m =>
    if h1 : ∀ n ∈ reducedShape m a.shape, n = 1 then
      some (a.squeeze m (by
        simp only [mask] at hmask
        split at hmask
        · cases hmask; simp [ndim]
        · exact length_axisMask hmask) h1)
    else none

/-- `squeeze` as in NumPy. Panics where NumPy raises. -/
def squeeze! (a : NDArray α) (axis : Option (List Int) := none) : NDArray α :=
  getOrPanic (a.squeeze? axis) "squeeze: invalid axes"

end NDArray

/-! ### Reversing axes -/

/-- The multi-index of the input of `flip` at the multi-index `i` of the result: the coordinates
along the axes where the mask is `true` are reversed. -/
@[expose] def flipIndex : List Bool → Shape → List Nat → List Nat
  | b :: m, n :: s, i :: is => (if b then n - 1 - i else i) :: flipIndex m s is
  | _, _, is => is

theorem inBounds_flipIndex : {m : List Bool} → {s : Shape} → {i : List Nat} → InBounds i s →
    InBounds (flipIndex m s i) s
  | b :: m, n :: s, i :: is, h => by
    refine ⟨?_, inBounds_flipIndex h.2⟩
    have := h.1
    split <;> lia
  | [], _, _, h => h
  | _ :: _, [], [], h => h
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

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

/-- Reverses the order of the entries along the axes where the mask `m` is `true`. This is an
affine gather, with negative strides along the reversed axes, computed row by row. -/
def flip (a : NDArray α) (m : List Bool) : NDArray α :=
  a.gatherCert a.shape (flipIndex m a.shape) (fun _ hj => inBounds_flipIndex hj)
    (flipAffine m a.shape (cstrides a.shape)).1 (flipAffine m a.shape (cstrides a.shape)).2
    (by rw [length_flipAffine, length_cstrides]) fun _ hj => by
      rw [flatIndex_eq_dot]
      exact dot_flipIndex hj (length_cstrides _)

/-- `flip` as in the array API: reverses the axes `axis`, possibly negative, or all axes if `axis` is
`none`. Returns `none` for an axis out of range or repeated, as NumPy. -/
def flip? (a : NDArray α) (axis : Option (List Int)) : Option (NDArray α) :=
  (axisMask a.ndim axis).map a.flip

/-- `flip` as in the array API. Panics where NumPy raises. -/
def flip! (a : NDArray α) (axis : Option (List Int) := none) : NDArray α :=
  getOrPanic (a.flip? axis) "flip: invalid axes"

end NDArray

/-! ### Rolling -/

/-- The multi-index of the input of `roll` at the multi-index `i` of the result: along axis `k`, the
coordinate is shifted back by `shifts[k]`, modulo the length of the axis. Missing shifts are `0`. -/
@[expose] def rollIndex : List Int → Shape → List Nat → List Nat
  | t :: ts, n :: s, i :: is => (((i : Int) - t) % (n : Int)).toNat :: rollIndex ts s is
  | _, _, is => is

theorem roll_lt {i n : Nat} (t : Int) (h : i < n) : (((i : Int) - t) % (n : Int)).toNat < n := by
  have hn : (0 : Int) < n := by lia
  have h1 := Int.emod_nonneg ((i : Int) - t) (Int.ne_of_gt hn)
  have h2 := Int.emod_lt_of_pos ((i : Int) - t) hn
  lia

theorem inBounds_rollIndex : {ts : List Int} → {s : Shape} → {i : List Nat} → InBounds i s →
    InBounds (rollIndex ts s i) s
  | t :: _, _ :: _, _ :: _, h => ⟨roll_lt t h.1, inBounds_rollIndex h.2⟩
  | [], _, _, h => h
  | _ :: _, [], [], h => h
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

/-- The shift `t mod n`, in `0, …, n - 1` for `n > 0`. -/
@[expose] def rollShift (n : Nat) (t : Int) : Nat := (t % (n : Int)).toNat

theorem rollShift_lt {n : Nat} (hn : 0 < n) (t : Int) : rollShift n t < n := by
  have h1 := Int.emod_nonneg t (by lia : (n : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos t (by lia : (0 : Int) < n)
  unfold rollShift
  lia

/-- The source position `(i - s) mod n` of the position `i < n` of a roll by `s < n`, computed with
natural numbers. -/
@[expose, inline] def rollNat (s n i : Nat) : Nat := if i < s then i + (n - s) else i - s

theorem rollNat_lt {s n i : Nat} (hs : s < n) (hi : i < n) : rollNat s n i < n := by
  unfold rollNat
  split <;> lia

namespace Storage

variable {α : Type u} [Storage α]

/-- The `P` rows of `L` entries of `src`, each rolled by `s ≤ L` positions: row `p` is the last `s`
entries of row `p` of `src`, then its first `L - s` entries, copied as two contiguous blocks. -/
@[inline] def rollRows (src : Buf α) (P L s : Nat) (h : P * L ≤ size src) (hs : s ≤ L) : Buf α :=
  ufold P (fun p hp acc =>
    let base := p * L
    appendSlice (appendSlice acc src (base + (L - s)) s (slab_bound h hp (by lia))) src base (L - s)
      (by have := slab_bound (o := 0) (len := L) h hp (by lia); lia))
    (empty (P * L))

theorem toArray_rollRows (src : Buf α) (P L s : Nat) (h : P * L ≤ size src) (hs : s ≤ L) :
    toArray (rollRows src P L s h hs) = Array.ofFn (fun k : Fin (P * L) =>
      (toArray src)[k / L * L + rollNat s L (k % L)]'(by
        rw [← size_eq]
        have h1 := div_lt_of_lt_mul' k.isLt
        have h2 := mod_lt_of_lt_mul' k.isLt
        have := slab_bound (o := rollNat s L (k % L)) (len := 1) h h1 (by
          unfold rollNat; split <;> lia)
        lia)) := by
  simp only [rollRows, ufold_eq_fold]
  rw [toArray_fold_chunks (K := L) P _ (fun p hp m hm => (toArray src)[p * L + rollNat s L m]'(by
      rw [← size_eq]
      have := slab_bound (o := rollNat s L m) (len := 1) h hp (by unfold rollNat; split <;> lia)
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

/-- The multi-index of the input of `rollFlat` at the multi-index `i` of the result: the position in
row-major order is shifted back by `t`, modulo the number of entries. -/
@[expose] def rollFlatIndex (s : Shape) (t : Int) (i : List Nat) : List Nat :=
  unflattenIndex s (((flatIndex s i : Int) - t) % (s.size : Int)).toNat

theorem inBounds_rollFlatIndex {s : Shape} {t : Int} {i : List Nat} (h : InBounds i s) :
    InBounds (rollFlatIndex s t i) s :=
  inBounds_unflattenIndex (roll_lt t (flatIndex_lt h))

namespace NDArray

variable {α : Type u} [Storage α]

/-- The `P` slabs of `L` entries of `a`, each rolled by `s ≤ L` positions in row-major order. -/
def rollSlabs (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L) : NDArray α where
  shape := a.shape
  buf := Storage.rollRows a.buf P L s (by rw [a.size_buf, h]; exact Nat.le_refl _) hs
  size_buf := by rw [Storage.size_rollRows, h]

/-- Rolls the axis `k` of `a`, of length `n`, by the shift `s < n`: the entry at `j` is the entry
of `a` at `j` with its coordinate `i` along `k` replaced by `rollNat s n i`. Each slab of the axes
from `k` on is rolled by `s` times the number of entries of the axes after `k`, as two contiguous
blocks. -/
def rollAxisBy (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat) (hn : n = a.shape[k]'hk)
    (hs : s < n) : NDArray α :=
  a.rollSlabs (Shape.size (a.shape.take k)) (n * Shape.size (a.shape.drop (k + 1)))
    (s * Shape.size (a.shape.drop (k + 1))) (by rw [hn, size_take_mul_drop hk])
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hs))

/-- Shifts the entries along the axis `k` by `t` positions, cyclically: the entry at `j` is the
entry of `a` at `j` with its coordinate `i` along `k` replaced by `(i - t) mod n`. Returns `a` itself
when the shift is a multiple of the length `n` of the axis. -/
def rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) : NDArray α :=
  let n := a.shape[k]'hk
  let s := rollShift n t
  if h : 0 < n ∧ s ≠ 0 then a.rollAxisBy k hk n s rfl (rollShift_lt h.1 t) else a

/-- Rolls the axes `k, k + 1, …` of `a` by the shifts `ts`, one axis after the other. -/
def rollFrom (a : NDArray α) : List Int → Nat → NDArray α
  | [], _ => a
  | t :: ts, k =>
    let b := a.rollFrom ts (k + 1)
    if hk : k < b.shape.length then b.rollAxis k hk t else b

/-- Shifts the entries along each axis `k` by `shifts[k]` positions, cyclically: the entry at `j`
is the entry of `a` at `rollIndex shifts a.shape j`. Each axis with a nonzero shift is rolled in one
pass, which copies the rows of the axes after it as contiguous blocks. -/
def roll (a : NDArray α) (shifts : List Int) : NDArray α :=
  a.rollFrom shifts 0

/-- Shifts the `n` entries of `a` by `s < n` positions in row-major order, cyclically: the entry at
row-major position `i` is the entry of `a` at `rollNat s n i`. -/
def rollFlatBy (a : NDArray α) (n s : Nat) (hn : n = a.shape.size) (hs : s < n) : NDArray α :=
  a.rollSlabs 1 n s (by rw [Nat.one_mul, hn]) (Nat.le_of_lt hs)

/-- Shifts the entries by `t` positions in row-major order, cyclically, keeping the shape: NumPy's
`roll` with `axis=None`. This copies two contiguous blocks. -/
def rollFlat (a : NDArray α) (t : Int) : NDArray α :=
  let n := a.shape.size
  if h : 0 < n then a.rollFlatBy n (rollShift n t) rfl (rollShift_lt h t) else a

/-- The total shift of each of `ndim` axes, from pairs of a shift and an axis: shifts along the same
axis add up, as in NumPy. -/
@[expose] def rollShifts (ndim : Nat) (pairs : List (Int × Nat)) : List Int :=
  (List.range ndim).map fun d => ((pairs.filter (·.2 == d)).map (·.1)).sum

/-- `roll` as in NumPy. With `axis = none`, the entries are shifted in row-major order by the sum of
`shift`. Otherwise each axis is normalized, `shift` and `axis` are broadcast together (equal lengths,
or one of length `1`), and shifts along the same axis add up. Returns `none` where NumPy raises:
an axis out of range, or lengths that do not broadcast. NumPy also raises for a 0-dimensional array
with an axis argument, even an empty one. -/
def roll? (a : NDArray α) (shift : List Int) (axis : Option (List Int)) : Option (NDArray α) :=
  match axis with
  | none => some (a.rollFlat shift.sum)
  | some axes =>
    match axes.mapM (normalizeAxis a.ndim) with
    | none => none
    | some axes =>
      let pairs : Option (List (Int × Nat)) :=
        if shift.length = axes.length then some (shift.zip axes)
        else if shift.length = 1 then some (axes.map fun ax => (shift.headD 0, ax))
        else if axes.length = 1 then some (shift.map fun t => (t, axes.headD 0))
        else none
      match pairs with
      | none => none
      | some pairs => if a.ndim = 0 then none else some (a.roll (rollShifts a.ndim pairs))

/-- `roll` as in NumPy. Panics where NumPy raises. -/
def roll! (a : NDArray α) (shift : List Int) (axis : Option (List Int) := none) : NDArray α :=
  getOrPanic (a.roll? shift axis) "roll: invalid shift or axes"

/-! ### Moving axes -/

/-- The permutation of `n` axes that moves the axes `src` to the positions `dst`, keeping the other
axes in order, computed as NumPy does: the other axes in order, then each axis of `src` inserted at
its destination, by increasing destination. -/
@[expose] def moveaxesPerm (n : Nat) (src dst : List Nat) : List Nat :=
  ((dst.zip src).mergeSort fun p q => p.1 ≤ q.1).foldl (fun order p => order.insertIdx p.1 p.2)
    ((List.range n).filter (· ∉ src))

/-- `moveaxis` as in the array API: moves the axes `source` to the positions `destination`, both
possibly negative. Returns `none` where NumPy raises: an axis out of range or repeated, or lists of
different lengths. The result is `a.permuteDims (moveaxesPerm …)`, whose entries `getElem_permuteDims`
gives. -/
def moveaxes? (a : NDArray α) (source destination : List Int) : Option (NDArray α) :=
  match source.mapM (normalizeAxis a.ndim), destination.mapM (normalizeAxis a.ndim) with
  | some src, some dst =>
    if src.Nodup ∧ dst.Nodup ∧ src.length = dst.length then a.permuteDims? (moveaxesPerm a.ndim src dst)
    else none
  | _, _ => none

/-- `moveaxis` as in the array API. Panics where NumPy raises. -/
def moveaxes! (a : NDArray α) (source destination : List Int) : NDArray α :=
  getOrPanic (a.moveaxes? source destination) "moveaxis: invalid axes"

end NDArray

end Numeric
