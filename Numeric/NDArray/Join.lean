/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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

## Computation

`concat`, `stack`, `select`, `tile`, `repeat`, `repeatBy`, `flip`, `roll`, `rollFlat`, `rollAxisBy`
and `rollSlabs` are specifications, `ofFn` or `gather` of an explicit index map. Their code, in the
`*Impl` twins that `@[csimp]` theorems substitute in compiled code, copies rows as contiguous blocks
(`Storage.concatRows`, `gatherAxis`, `Storage.rollRows`) or runs an affine gather (`gatherAffine`).
The other functions of this file, and the modules that import it, call the specifications.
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

/-- The row-major position of `j.set k x` in `s.set k n`, from the parts of `j` before and after
`k`. -/
theorem flatIndex_set_set {s : Shape} {k : Nat} (hk : k < s.length) {j : List Nat}
    (hj : j.length = s.length) (n x : Nat) :
    flatIndex (s.set k n) (j.set k x) = flatIndex (s.take k) (j.take k) * (n * size (s.drop (k + 1))) +
      x * size (s.drop (k + 1)) + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  rw [List.set_eq_take_append_cons_drop, List.set_eq_take_append_cons_drop]
  simp only [hk, show k < j.length by lia, ↓reduceIte]
  rw [flatIndex_append (by simp; lia), flatIndex_cons_cons, size_cons, Nat.add_assoc]

theorem flatIndex_eq_set {s : Shape} {k : Nat} (hk : k < s.length) {j : List Nat}
    (hj : j.length = s.length) :
    flatIndex s j = flatIndex (s.take k) (j.take k) * (s[k] * size (s.drop (k + 1))) +
      j[k]'(by lia) * size (s.drop (k + 1)) + flatIndex (s.drop (k + 1)) (j.drop (k + 1)) := by
  have := flatIndex_set_set hk hj s[k] (j[k]'(by lia))
  rwa [List.set_getElem_self, List.set_getElem_self] at this

theorem InBounds.take_drop_of_set {s : Shape} {k n : Nat} (hk : k < s.length) {j : List Nat}
    (hj : InBounds j (s.set k n)) :
    InBounds (j.take k) (s.take k) ∧ InBounds (j.drop (k + 1)) (s.drop (k + 1)) := by
  rw [List.set_eq_take_append_cons_drop] at hj
  simp only [hk, ↓reduceIte] at hj
  have hj' : InBounds j (s.take k ++ ([n] ++ s.drop (k + 1))) := hj
  have hl : (s.take k).length = k := by simp; lia
  obtain ⟨h1, -, h3, -⟩ := hj'.parts
  rw [hl] at h1 h3
  exact ⟨h1, by simpa using h3⟩

theorem flatIndex_take_one_drop {j : List Nat} {k n : Nat} (h : k < j.length) :
    flatIndex [n] ((j.drop k).take 1) = j[k] := by
  rw [List.drop_eq_getElem_cons h]
  simp only [List.take_succ_cons, List.take_zero, flatIndex_cons_cons, size_nil, Nat.mul_one,
    flatIndex_nil_left, Nat.add_zero]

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

theorem rowEntry_congr {P p : Nat} (hp : p < P) (srcs : List (Storage.RowSrc α P)) {r r' : Nat}
    (hr : r < (srcs.map (·.len)).sum) (hr' : r' < (srcs.map (·.len)).sum) (e : r = r') :
    Storage.rowEntry p hp srcs r hr = Storage.rowEntry p hp srcs r' hr' := by
  subst e; rfl

theorem rowEntry_rowSrcs_concat {P B axis p : Nat} (hp : p < P) {b : Nat} (hb : b < B) :
    ∀ (as : List (NDArray α)) (hle : ∀ a ∈ as, P * (a.shape.getD axis 0 * B) ≤ a.shape.size)
      (i c x : Nat) (_ : locate (concatLengths (shapes as) axis) i = (c, x)) (hc : c < as.length)
      (hx : x < (as[c]'hc).shape.getD axis 0)
      (hr : i * B + b < ((rowSrcs P (fun a => a.shape.getD axis 0 * B) as hle).map (·.len)).sum),
      Storage.rowEntry p hp (rowSrcs P (fun a => a.shape.getD axis 0 * B) as hle) (i * B + b) hr =
        (as[c]'hc).toArray[p * ((as[c]'hc).shape.getD axis 0 * B) + (x * B + b)]'(by
          rw [size_toArray]
          exact Nat.mul_mul_add_mul_add_lt_of_mul_mul_le hp (hle _ (List.getElem_mem hc)) hx hb)
  | [], _, _, _, _, _, hc, _, _ => by simp at hc
  | a :: as, hle, i, c, x, hloc, hc, hx, hr => by
    have hloc' : locate (a.shape.getD axis 0 :: concatLengths (shapes as) axis) i = (c, x) := hloc
    by_cases hi : i < a.shape.getD axis 0
    · simp only [locate, hi, ↓reduceIte, Prod.mk.injEq] at hloc'
      obtain ⟨rfl, rfl⟩ := hloc'
      have hlt : i * B + b < a.shape.getD axis 0 * B := by
        have := Nat.mul_add_le_mul_of_lt (n := B) hi
        lia
      simp only [rowSrcs, Storage.rowEntry, hlt, ↓reduceDIte]
      rfl
    · simp only [locate, hi, ↓reduceIte, Prod.mk.injEq] at hloc'
      obtain ⟨hc', hx'⟩ := hloc'
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by lia⟩
      have hlt : ¬ i * B + b < a.shape.getD axis 0 * B := by
        have := Nat.mul_le_mul_right B (Nat.le_of_not_lt hi)
        lia
      have e : i * B + b - a.shape.getD axis 0 * B = (i - a.shape.getD axis 0) * B + b := by
        rw [Nat.sub_mul]
        have := Nat.mul_le_mul_right B (Nat.le_of_not_lt hi)
        lia
      simp only [rowSrcs, Storage.rowEntry, hlt, ↓reduceDIte]
      have hr' : (i - a.shape.getD axis 0) * B + b <
          ((rowSrcs P (fun a => a.shape.getD axis 0 * B) as
            fun b hb => hle b (List.mem_cons_of_mem _ hb)).map (·.len)).sum := by
        simp only [rowSrcs, List.map_cons, List.sum_cons] at hr
        lia
      rw [rowEntry_congr hp _ _ hr' e]
      exact rowEntry_rowSrcs_concat hp hb as _ (i - a.shape.getD axis 0) c' x
        (by rw [← hx']; exact Prod.ext (Nat.succ.inj hc') rfl) (by simpa using hc) hx hr'

theorem rowEntry_rowSrcs_stack {P B p : Nat} (hp : p < P) {b : Nat} (hb : b < B) :
    ∀ (as : List (NDArray α)) (hle : ∀ a ∈ as, P * B ≤ a.shape.size) (c : Nat) (hc : c < as.length)
      (hr : c * B + b < ((rowSrcs P (fun _ => B) as hle).map (·.len)).sum),
      Storage.rowEntry p hp (rowSrcs P (fun _ => B) as hle) (c * B + b) hr =
        (as[c]'hc).toArray[p * B + b]'(by
          rw [size_toArray]
          have := Nat.mul_add_add_le_of_mul_le (o := b) (len := 1) (hle _ (List.getElem_mem hc)) hp (by lia)
          lia)
  | [], _, _, hc, _ => by simp at hc
  | a :: as, hle, 0, hc, hr => by
    simp only [rowSrcs, Storage.rowEntry, Nat.zero_mul, Nat.zero_add, hb, ↓reduceDIte]
    rfl
  | a :: as, hle, c + 1, hc, hr => by
    have hlt : ¬ (c + 1) * B + b < B := by rw [Nat.succ_mul]; lia
    simp only [rowSrcs, Storage.rowEntry, hlt, ↓reduceDIte]
    have hr' : c * B + b < ((rowSrcs P (fun _ => B) as
        fun b hb => hle b (List.mem_cons_of_mem _ hb)).map (·.len)).sum := by
      simp only [rowSrcs, List.map_cons, List.sum_cons] at hr
      rw [Nat.succ_mul] at hr
      lia
    rw [rowEntry_congr hp _ _ hr' (by rw [Nat.succ_mul]; lia)]
    exact rowEntry_rowSrcs_stack hp hb as _ c (by simpa using hc) hr'

/-- Concatenates the arrays `as` along `axis`: position `i` along `axis` of the result is position
`(locate ns i).2` of the array `(locate ns i).1`, where `ns` lists the lengths of the arrays along
`axis`. This is the specification; the code is `concatImpl` (`concat_eq_concatImpl`). -/
@[expose] noncomputable def concat (as : List (NDArray α)) (axis : Nat)
    (h : ConcatCompat (shapes as) axis) : NDArray α :=
  ofFn (concatShape (shapes as) axis) fun j hj =>
    (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h hj))[
      j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h hj)

/-- The code of `concat`: each array is read as rows of the axes from `axis` on, which are copied
side by side (`Storage.concatRows`). -/
def concatImpl (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    NDArray α where
  shape := concatShape (shapes as) axis
  buf := Storage.concatRows (Shape.size (((shapes as).headD []).take axis))
    (rowSrcs _ (fun a => a.shape.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)))
      as (concat_le h))
  size_buf := by rw [Storage.size_concatRows, concat_size h]

theorem shape_concatImpl (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    (concatImpl as axis h).shape = concatShape (shapes as) axis := by
  rfl

theorem getElem_concatImpl (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis)
    (j : List Nat) (hj : InBounds j (concatImpl as axis h).shape) :
    (concatImpl as axis h)[j] =
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h
        (by rwa [shape_concatImpl] at hj)))[
        j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h
          (by rwa [shape_concatImpl] at hj)) := by
  have hj' : InBounds j (concatShape (shapes as) axis) := hj
  have hax := h.axis_lt
  have hjl : j.length = ((shapes as).headD []).length := by
    rw [hj'.length_eq]; simp [concatShape]
  have hjax : j.getD axis 0 < (concatLengths (shapes as) axis).sum := h.getD_lt hj'
  have hc := concat_locate_lt h hj'
  have hx := locate_snd_lt hjax
  obtain ⟨hp, hb⟩ := hj'.take_drop_of_set hax
  have hL : ((rowSrcs _ (fun a => a.shape.getD axis 0 *
      Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum =
      (concatLengths (shapes as) axis).sum * Shape.size (((shapes as).headD []).drop (axis + 1)) := by
    rw [map_len_rowSrcs, sum_map_mul_right]
    simp only [concatLengths, List.map_map]
    rfl
  have hout : flatIndex (concatImpl as axis h).shape j =
      flatIndex (((shapes as).headD []).take axis) (j.take axis) *
        ((rowSrcs _ (fun a => a.shape.getD axis 0 *
          Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum +
        (j.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)) +
          flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1))) := by
    rw [hL, shape_concatImpl, concatShape]
    conv => lhs; rw [← List.set_getElem_self (as := j) (by lia : axis < j.length)]
    rw [flatIndex_set_set hax hjl, ← List.getElem_eq_getD (h := by lia) 0, Nat.add_assoc]
  have hmem : (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'hc).shape ∈ shapes as :=
    List.mem_map_of_mem (List.getElem_mem hc)
  have hsrc : flatIndex (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'hc).shape
      (j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2) =
      flatIndex (((shapes as).headD []).take axis) (j.take axis) *
        ((as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'hc).shape.getD axis 0 *
          Shape.size (((shapes as).headD []).drop (axis + 1))) +
        ((locate (concatLengths (shapes as) axis) (j.getD axis 0)).2 *
          Shape.size (((shapes as).headD []).drop (axis + 1)) +
          flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1))) := by
    conv => lhs; rw [h.eq_set hmem]
    rw [flatIndex_set_set hax hjl, Nat.add_assoc]
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [hout, hsrc]
  have hr : j.getD axis 0 * Shape.size (((shapes as).headD []).drop (axis + 1)) +
      flatIndex (((shapes as).headD []).drop (axis + 1)) (j.drop (axis + 1)) <
      ((rowSrcs _ (fun a => a.shape.getD axis 0 *
        Shape.size (((shapes as).headD []).drop (axis + 1))) as (concat_le h)).map (·.len)).sum := by
    rw [hL]
    have := Nat.mul_add_le_mul_of_lt (n := Shape.size (((shapes as).headD []).drop (axis + 1))) hjax
    have := flatIndex_lt hb
    lia
  exact (Storage.getElem_toArray_concatRows _ _ (flatIndex_lt hp) hr _).trans
    (rowEntry_rowSrcs_concat (flatIndex_lt hp) (flatIndex_lt hb) as _ _ _ _ rfl hc
      (by have := hx; simpa [concatLengths, List.getD_eq_getElem?_getD] using this) hr)

/-- The code of `concat` computes `concat`. -/
@[csimp] theorem concat_eq_concatImpl : @concat = @concatImpl := by
  funext α _ as axis h
  refine NDArray.ext (shape_concatImpl as axis h).symm fun j hj _ => ?_
  rw [getElem_concatImpl]
  simp only [concat, getElem_ofFn]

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
@[expose] def concatFlat (as : List (NDArray α)) (h : as ≠ []) : NDArray α :=
  concat (as.map flatten) 0 (concatCompat_flatten h)

/-- Concatenation as in the array API: along `axis`, possibly negative, or of the flattened arrays
if `axis` is `none`. Returns `none` where NumPy raises: for an empty list, for 0-dimensional arrays
with an axis, for an axis out of range and for shapes that disagree outside `axis`. -/
@[expose] def concat? (as : List (NDArray α)) (axis : Option Int) : Option (NDArray α) :=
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
  rw [map_len_rowSrcs, sum_map_const, List.insertIdx_eq_take_append_cons_drop hax, size_append, size_cons]

/-- Stacks the arrays `as`, all of shape `s`, along a new axis at position `axis`: the result at `j`
is the entry of the array `j[axis]` at `j` without its coordinate `axis`. This is the specification;
the code is `stackImpl` (`stack_eq_stackImpl`). -/
@[expose] noncomputable def stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) : NDArray α :=
  ofFn (s.insertIdx axis as.length) fun j hj =>
    (as[j.getD axis 0]'(stack_getD_lt hax hj))[j.eraseIdx axis]'(by
      rw [hs _ (List.getElem_mem _)]; exact stack_inBounds hj)

/-- The code of `stack`: each array is read as rows of the axes from `axis` on, which are copied side
by side (`Storage.concatRows`). -/
def stackImpl (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s) (axis : Nat)
    (hax : axis ≤ s.length) : NDArray α where
  shape := s.insertIdx axis as.length
  buf := Storage.concatRows (Shape.size (s.take axis))
    (rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis))
  size_buf := by rw [Storage.size_concatRows, stack_size hs hax]

theorem shape_stackImpl (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) :
    (stackImpl as s hs axis hax).shape = s.insertIdx axis as.length := by
  rfl

theorem getElem_stackImpl (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) (j : List Nat)
    (hj : InBounds j (stackImpl as s hs axis hax).shape) :
    (stackImpl as s hs axis hax)[j] =
      (as[j.getD axis 0]'(stack_getD_lt hax (by rwa [shape_stackImpl] at hj)))[j.eraseIdx axis]'(by
        rw [hs _ (List.getElem_mem _)]
        exact stack_inBounds (by rwa [shape_stackImpl] at hj)) := by
  have hj' : InBounds j (s.insertIdx axis as.length) := hj
  have hjl : j.length = s.length + 1 := by
    rw [hj'.length_eq, List.length_insertIdx_of_le_length hax]
  have hc : j.getD axis 0 < as.length := stack_getD_lt hax hj'
  rw [List.insertIdx_eq_take_append_cons_drop hax] at hj'
  have hsplit : j = j.take axis ++ j.getD axis 0 :: j.drop (axis + 1) := by
    rw [← List.getElem_eq_getD (h := by lia) 0, List.take_append_getElem_cons_drop]
  have hj'' := hj'
  rw [hsplit] at hj''
  have hlen : (j.take axis).length = (s.take axis).length := by simp; lia
  have hp := hj''.append_left hlen
  have hb := (hj''.append_right hlen).2
  have hout : flatIndex (stackImpl as s hs axis hax).shape j =
      flatIndex (s.take axis) (j.take axis) *
        ((rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis)).map (·.len)).sum +
        (j.getD axis 0 * Shape.size (s.drop axis) + flatIndex (s.drop axis) (j.drop (axis + 1))) := by
    rw [map_len_rowSrcs, sum_map_const, shape_stackImpl, List.insertIdx_eq_take_append_cons_drop hax]
    conv => lhs; rw [hsplit]
    rw [flatIndex_append hlen, flatIndex_cons_cons, size_cons]
  have hsrc : flatIndex (as[j.getD axis 0]'hc).shape (j.eraseIdx axis) =
      flatIndex (s.take axis) (j.take axis) * Shape.size (s.drop axis) +
        flatIndex (s.drop axis) (j.drop (axis + 1)) := by
    rw [hs _ (List.getElem_mem hc), List.eraseIdx_eq_take_drop_succ]
    conv => lhs; rw [← List.take_append_drop axis s]
    rw [flatIndex_append hlen]
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp only [hout, hsrc]
  have hr : j.getD axis 0 * Shape.size (s.drop axis) + flatIndex (s.drop axis) (j.drop (axis + 1)) <
      ((rowSrcs _ (fun _ => Shape.size (s.drop axis)) as (stack_le hs axis)).map (·.len)).sum := by
    rw [map_len_rowSrcs, sum_map_const]
    have := Nat.mul_add_le_mul_of_lt (n := Shape.size (s.drop axis)) hc
    have := flatIndex_lt hb
    lia
  exact (Storage.getElem_toArray_concatRows _ _ (flatIndex_lt hp) hr _).trans
    (rowEntry_rowSrcs_stack (flatIndex_lt hp) (flatIndex_lt hb) as _ _ hc hr)

/-- The code of `stack` computes `stack`. -/
@[csimp] theorem stack_eq_stackImpl : @stack = @stackImpl := by
  funext α _ as s hs axis hax
  refine NDArray.ext (shape_stackImpl as s hs axis hax).symm fun j hj _ => ?_
  rw [getElem_stackImpl]
  simp only [stack, getElem_ofFn]

theorem stack_axis_le {a : NDArray α} {axis : Int} {k : Nat}
    (hk : normalizeAxis (a.ndim + 1) axis = some k) : k ≤ a.shape.length := by
  have := normalizeAxis_lt hk
  simp only [ndim] at this
  lia

/-- Stacking as in the array API: along a new axis `axis`, possibly negative, counted in the result.
Returns `none` where NumPy raises: for an empty list, arrays of different shapes or an axis out of
range. -/
@[expose] def stack? (as : List (NDArray α)) (axis : Int) : Option (NDArray α) :=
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
  rw [List.insertIdx_eq_take_append_cons_drop (by lia), List.eraseIdx_eq_take_drop_succ]
  conv => lhs; rw [← List.take_append_getElem_cons_drop cs hax]
  conv => rhs; rw [← List.take_append_drop axis j]
  rw [dot_append hl, dot_append hl, dot_cons_cons]
  lia

theorem length_eraseIdx_cstrides {s : Shape} {axis : Nat} :
    ((cstrides s).eraseIdx axis).length = (s.eraseIdx axis).length := by
  simp [List.length_eraseIdx]

/-- The subarray at position `k` along `axis`, `a[:, …, :, k]`: the entry at `j` is the entry of
`a` at `j` with `k` inserted at position `axis`. This is the specification; the code is
`selectImpl` (`select_eq_selectImpl`). -/
@[expose] noncomputable def select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) :
    NDArray α :=
  a.gather (a.shape.eraseIdx axis) (fun j => j.insertIdx axis k) fun _ hj => select_inBounds hk hj

/-- The code of `select`: an affine gather, computed row by row. -/
def selectImpl (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) : NDArray α :=
  a.gatherCert (a.shape.eraseIdx axis) (fun j => j.insertIdx axis k)
    (fun _ hj => select_inBounds hk hj) ((k : Int) * (cstrides a.shape)[axis]'(by
      rw [length_cstrides]; exact select_axis_lt hk))
    ((cstrides a.shape).eraseIdx axis) length_eraseIdx_cstrides fun j hj => by
      have hax := select_axis_lt hk
      rw [flatIndex_eq_dot, dot_insertIdx (by rw [length_cstrides]; exact hax)
        (by rw [hj.length_eq, length_cstrides, List.length_eraseIdx_of_lt hax]; lia)]

/-- The code of `select` computes `select`. -/
@[csimp] theorem select_eq_selectImpl : @select = @selectImpl := by
  funext α _ a axis k hk
  apply NDArray.ext (by
    simp only [select, selectImpl, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro j _ _
  simp only [select, selectImpl, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

/-- Splits `a` along `axis` into the list of its subarrays `a.select axis k`, as the array API's
`unstack`. -/
@[expose] def unstack (a : NDArray α) (axis : Nat) : List (NDArray α) :=
  List.ofFn fun k : Fin (a.shape.getD axis 0) => a.select axis k k.2

/-- `unstack` as in the array API, with a possibly negative axis. Returns `none` for an axis out of
range, in particular for 0-dimensional arrays, as NumPy. -/
@[expose] def unstack? (a : NDArray α) (axis : Int) : Option (List (NDArray α)) :=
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

/-- The multi-index of the view of `tile` at the multi-index `j` of the result: each coordinate
`x` along an axis of length `n * r` is split into `x / n` and `x % n`. -/
def tileSplit : Shape → List Nat → List Nat
  | n :: ns, x :: js => x / n :: x % n :: tileSplit ns js
  | _, _ => []

theorem tileSplit_spec : {ns rs : Shape} → {j : List Nat} → ns.length = rs.length →
    InBounds j (List.zipWith (· * ·) ns rs) →
    InBounds (tileSplit ns j) (tileView rs ns) ∧
      flatIndex (tileView rs ns) (tileSplit ns j) = flatIndex (List.zipWith (· * ·) ns rs) j
  | n :: ns, r :: rs, x :: js, hl, hj => by
    have hx : x < n * r := hj.1
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    obtain ⟨ih1, ih2⟩ := tileSplit_spec (ns := ns) (rs := rs) (by simpa using hl) hj.2
    refine ⟨⟨(Nat.div_lt_iff_lt_mul hn).2 (by rw [Nat.mul_comm]; exact hx), Nat.mod_lt _ hn, ih1⟩, ?_⟩
    have hsz := size_tileView rs ns (by simp at hl; lia)
    simp only [tileSplit, tileView, List.zipWith_cons_cons, flatIndex_cons_cons, size_cons, ih2, hsz]
    rw [← Nat.mul_assoc, Nat.mul_comm (x / n) n, ← Nat.add_assoc, ← Nat.add_mul, Nat.div_add_mod]
  | [], [], [], _, _ => ⟨trivial, rfl⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => hj.elim
  | [], [], _ :: _, _, hj => hj.elim

theorem tileViewSource_tileSplit : (ns : Shape) → (j : List Nat) → j.length = ns.length →
    tileViewSource (tileSplit ns j) = List.zipWith (· % ·) j ns
  | n :: ns, x :: js, h => by
    simp [tileSplit, tileViewSource, tileViewSource_tileSplit ns js (by simpa using h)]
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem flatIndex_replicate_zero (k : Nat) :
    flatIndex (List.replicate k 1) (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem flatIndex_tileSource {s : Shape} {reps : List Nat} {j : List Nat}
    (hj : j.length = max reps.length s.length) :
    flatIndex (padLeft s reps.length) (List.zipWith (· % ·) j (padLeft s reps.length)) =
      flatIndex s (tileSource s reps j) := by
  unfold tileSource padLeft
  generalize hk : reps.length - s.length = k
  have hjk : (j.take k).length = k := by simp; lia
  have e : List.zipWith (· % ·) j (List.replicate k 1 ++ s) =
      List.replicate k 0 ++ List.zipWith (· % ·) (j.drop k) s := by
    conv => lhs; rw [← List.take_append_drop k j]
    rw [List.zipWith_append (by simp; lia)]
    have e1 : List.replicate k 1 = List.replicate (j.take k).length 1 := by rw [hjk]
    rw [e1, List.zipWith_mod_replicate_one, hjk]
  rw [e, List.drop_left' (by simp), flatIndex_append (by simp), flatIndex_replicate_zero]
  simp

namespace NDArray

variable {α : Type u} [Storage α]

/-- Repeats `a` `reps[k]` times along each axis `k`, as NumPy's `tile`: the shape of `a` and `reps`
are first padded on the left with `1`s to the same length, and the entry at `j` is the entry of `a`
at `tileSource a.shape reps j`. This is the specification; the code is `tileImpl`
(`tile_eq_tileImpl`). -/
@[expose] noncomputable def tile (a : NDArray α) (reps : List Nat) : NDArray α :=
  a.gather (tileShape a.shape reps) (tileSource a.shape reps) fun _ hj => inBounds_tileSource hj

/-- The code of `tile`: an affine gather to the view `tileView` of the result, computed row by row,
followed by a reshape. -/
def tileImpl (a : NDArray α) (reps : List Nat) : NDArray α :=
  (a.gatherAffine (tileView (padLeft reps a.shape.length) (padLeft a.shape reps.length)) 0
    (tileStrides (padLeft reps a.shape.length) (cstrides (padLeft a.shape reps.length)))
    (by rw [length_tileStrides _ _ (by simp; lia), length_tileView _ _ (by simp; lia)])
    (tile_affineValid a reps)).reshape (tileShape a.shape reps) (by
      rw [shape_gatherAffine, size_tileView _ _ (by simp; lia)]
      rfl)

theorem shape_tileImpl (a : NDArray α) (reps : List Nat) :
    (a.tileImpl reps).shape = tileShape a.shape reps := by
  rfl

theorem getElem_tileImpl (a : NDArray α) (reps : List Nat) (j : List Nat)
    (hj : InBounds j (a.tileImpl reps).shape) :
    (a.tileImpl reps)[j] = a[tileSource a.shape reps j]'(inBounds_tileSource
      (by rwa [shape_tileImpl] at hj)) := by
  have hj' : InBounds j (tileShape a.shape reps) := hj
  have hl : (padLeft a.shape reps.length).length = (padLeft reps a.shape.length).length := by
    simp; lia
  obtain ⟨hin, hflat⟩ := tileSplit_spec hl hj'
  refine (getElem_reshape _ _ _ j _).trans ?_
  rw [getElem_gatherAffine, getElem_eq_toArray]
  congr 1
  rw [shape_gatherAffine, show tileShape a.shape reps = List.zipWith (· * ·)
    (padLeft a.shape reps.length) (padLeft reps a.shape.length) from rfl, ← hflat,
    unflattenIndex_flatIndex hin, dot_tileStrides hin,
    tileViewSource_tileSplit _ _ (by rw [hj'.length_eq]; simp [tileShape]; lia), ← flatIndex_eq_dot,
    flatIndex_tileSource (by rw [hj'.length_eq]; simp [tileShape]; lia)]
  lia

/-- The code of `tile` computes `tile`. -/
@[csimp] theorem tile_eq_tileImpl : @tile = @tileImpl := by
  funext α _ a reps
  refine NDArray.ext (shape_tileImpl a reps).symm fun j hj _ => ?_
  rw [getElem_tileImpl]
  simp only [tile, getElem_gather]

/-- `tile` with repetitions given as integers, as NumPy. Returns `none` where NumPy raises: for a
negative repetition along an axis of nonzero length, or of an array with entries. NumPy accepts
negative repetitions along axes of length `0` of empty arrays, which then give `0` as `0`
repetitions do. -/
@[expose] def tile? (a : NDArray α) (reps : List Int) : Option (NDArray α) :=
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

theorem repeatBy_inBounds {s : Shape} {k : Nat} (hk : k < s.length) {tab : Array Nat}
    (htab : ∀ i (hi : i < tab.size), tab[i] < s[k]) {j : List Nat}
    (hj : InBounds j (s.set k tab.size)) : InBounds (j.set k (tab.getD (j.getD k 0) 0)) s := by
  have hlt : j.getD k 0 < tab.size := by
    have := hj.getD_lt (k := k) (by simpa using hk)
    simpa using this
  have := hj.set_set (n := s[k]) (x := tab.getD (j.getD k 0) 0) (by
    rw [← Array.getElem_eq_getD (h := hlt) 0]; exact htab _ hlt)
  rwa [List.set_getElem_self] at this

/-- Repeats each position along the axis `k` of `a` as the table `tab` says: position `i` along `k`
of the result is position `tab[i]` of `a`. This is the specification; the code is `repeatByImpl`
(`repeatBy_eq_repeatByImpl`). -/
@[expose] noncomputable def repeatBy (a : NDArray α) (k : Nat) (hk : k < a.shape.length)
    (tab : Array Nat) (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) : NDArray α :=
  a.gather (a.shape.set k tab.size) (fun j => j.set k (tab.getD (j.getD k 0) 0))
    fun _ hj => repeatBy_inBounds hk htab hj

/-- The code of `repeatBy`: a gather along the axis `k`, which copies the rows of the axes after
`k` as contiguous blocks. -/
def repeatByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) : NDArray α :=
  a.gatherAxis k hk [tab.size] (a.shape.set k tab.size) (by
      rw [List.set_eq_take_append_cons_drop]
      simp only [show k < a.shape.length from hk, ↓reduceIte]
      rfl)
    fun i hi => ⟨tab[i]'(by simpa using hi), htab i _⟩

theorem shape_repeatByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) :
    (a.repeatByImpl k hk tab htab).shape = a.shape.set k tab.size := by
  rfl

theorem getElem_repeatByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (tab : Array Nat)
    (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) (j : List Nat)
    (hj : InBounds j (a.repeatByImpl k hk tab htab).shape) :
    (a.repeatByImpl k hk tab htab)[j] = a[j.set k (tab.getD (j.getD k 0) 0)]'(
      repeatBy_inBounds hk htab (by rwa [shape_repeatByImpl] at hj)) := by
  have hj' : InBounds j (a.shape.set k tab.size) := by rwa [shape_repeatByImpl] at hj
  have hl : k < j.length := by rw [hj'.length_eq, List.length_set]; exact hk
  have hlt : j.getD k 0 < tab.size := by
    have := hj'.getD_lt (k := k) (by simpa using hk)
    simpa using this
  simp only [repeatByImpl, getElem_gatherAxis]
  refine getElem_congr ?_ _
  conv => rhs; rw [List.set_eq_take_append_cons_drop, ← Array.getElem_eq_getD (h := hlt) 0]
  simp only [hl, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add,
    flatIndex_take_one_drop hl, ← List.getElem_eq_getD (h := hl) 0]

/-- The code of `repeatBy` computes `repeatBy`. -/
@[csimp] theorem repeatBy_eq_repeatByImpl : @repeatBy = @repeatByImpl := by
  funext α _ a k hk tab htab
  refine NDArray.ext (shape_repeatByImpl a k hk tab htab).symm fun j hj _ => ?_
  rw [getElem_repeatByImpl]
  simp only [repeatBy, getElem_gather]

/-- Repeats each position `k` along `axis` `repeats[k]` times, as the array API's `repeat`: position
`i` along `axis` of the result is position `(locate repeats i).1` of `a`. This is the specification;
the code is `repeatImpl` (`repeat_eq_repeatImpl`). -/
@[expose] noncomputable def «repeat» (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) : NDArray α :=
  a.gather (a.shape.set axis repeats.sum) (fun j => j.set axis (locate repeats (j.getD axis 0)).1)
    fun _ hj => repeat_inBounds h hj

/-- The code of `repeat`: `repeatBy`, with the source positions computed once, in a table. -/
def repeatImpl (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) : NDArray α :=
  if hk : axis < a.shape.length then a.repeatBy axis hk (repeatTable repeats 0 #[]) (repeatTable_lt h hk)
  else a

theorem shape_repeatImpl (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) :
    (a.repeatImpl axis repeats h).shape = a.shape.set axis repeats.sum := by
  unfold repeatImpl
  split
  · simp [repeatBy, size_repeatTable]
  · rename_i hk
    rw [List.set_eq_of_length_le (by lia)]

theorem getElem_repeatImpl (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) (j : List Nat)
    (hj : InBounds j (a.repeatImpl axis repeats h).shape) :
    (a.repeatImpl axis repeats h)[j] = a[j.set axis (locate repeats (j.getD axis 0)).1]'(
      repeat_inBounds h (by rwa [shape_repeatImpl] at hj)) := by
  have hj' : InBounds j (a.shape.set axis repeats.sum) := by rwa [shape_repeatImpl] at hj
  by_cases hk : axis < a.shape.length
  · have e : a.repeatImpl axis repeats h = a.repeatBy axis hk (repeatTable repeats 0 #[])
        (repeatTable_lt h hk) := by
      unfold repeatImpl; simp only [hk, ↓reduceDIte]
    have hlt : j.getD axis 0 < (repeatTable repeats 0 #[]).size := by
      have := hj'.getD_lt (k := axis) (by simpa using hk)
      simpa [size_repeatTable] using this
    rw [getElem_of_eq e]
    simp only [repeatBy, getElem_gather]
    refine getElem_congr ?_ _
    rw [← Array.getElem_eq_getD (h := hlt) 0, getElem_repeatTable]
    simp
  · have e : a.repeatImpl axis repeats h = a := by
      unfold repeatImpl; simp only [hk, ↓reduceDIte]
    rw [getElem_of_eq e]
    refine getElem_congr ?_ _
    rw [List.set_eq_of_length_le]
    rw [hj'.length_eq, List.length_set]
    lia

/-- The code of `repeat` computes `repeat`. -/
@[csimp] theorem repeat_eq_repeatImpl : @«repeat» = @repeatImpl := by
  funext α _ a axis repeats h
  refine NDArray.ext (shape_repeatImpl a axis repeats h).symm fun j hj _ => ?_
  rw [getElem_repeatImpl]
  simp only [«repeat», getElem_gather]

/-- `repeat` as in the array API: `repeats` has one entry per position along `axis`, or a single
entry used for all of them; with `axis = none`, `a` is flattened first. As NumPy, a 0-dimensional
array accepts the axes `0` and `-1`, and is then flattened. Returns `none` where NumPy raises: a
negative repetition (after broadcasting a single one), a list of repetitions of the wrong length or
an axis out of range. -/
@[expose] def repeat? (a : NDArray α) (repeats : List Int) (axis : Option Int) :
    Option (NDArray α) :=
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
@[expose] def squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) : NDArray α :=
  a.reshape (keptShape m a.shape) (size_keptShape hm h1)

/-- `squeeze` as in NumPy: removes the axes `axis`, possibly negative, or all axes of length `1` if
`axis` is `none`. Returns `none` where NumPy raises: an axis out of range or repeated, or of length
other than `1`. -/
@[expose] def squeeze? (a : NDArray α) (axis : Option (List Int)) : Option (NDArray α) :=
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

/-- Reverses the order of the entries along the axes where the mask `m` is `true`: the entry at `j`
is the entry of `a` at `flipIndex m a.shape j`. This is the specification; the code is `flipImpl`
(`flip_eq_flipImpl`). -/
@[expose] noncomputable def flip (a : NDArray α) (m : List Bool) : NDArray α :=
  a.gather a.shape (flipIndex m a.shape) fun _ hj => inBounds_flipIndex hj

/-- The code of `flip`: an affine gather, with negative strides along the reversed axes, computed
row by row. -/
def flipImpl (a : NDArray α) (m : List Bool) : NDArray α :=
  a.gatherCert a.shape (flipIndex m a.shape) (fun _ hj => inBounds_flipIndex hj)
    (flipAffine m a.shape (cstrides a.shape)).1 (flipAffine m a.shape (cstrides a.shape)).2
    (by rw [length_flipAffine, length_cstrides]) fun _ hj => by
      rw [flatIndex_eq_dot]
      exact dot_flipIndex hj (length_cstrides _)

/-- The code of `flip` computes `flip`. -/
@[csimp] theorem flip_eq_flipImpl : @flip = @flipImpl := by
  funext α _ a m
  apply NDArray.ext (by
    simp only [flip, flipImpl, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro j _ _
  simp only [flip, flipImpl, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

/-- `flip` as in the array API: reverses the axes `axis`, possibly negative, or all axes if `axis` is
`none`. Returns `none` for an axis out of range or repeated, as NumPy. -/
@[expose] def flip? (a : NDArray α) (axis : Option (List Int)) : Option (NDArray α) :=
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

theorem inBounds_rollIndex : {ts : List Int} → {s : Shape} → {i : List Nat} → InBounds i s →
    InBounds (rollIndex ts s i) s
  | t :: _, _ :: _, _ :: _, h => ⟨Int.toNat_sub_emod_lt t h.1, inBounds_rollIndex h.2⟩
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

theorem rollNat_rollShift {n i : Nat} (t : Int) (hi : i < n) :
    rollNat (rollShift n t) n i = (((i : Int) - t) % (n : Int)).toNat := by
  have hn : (0 : Int) < n := by lia
  have h1 := Int.emod_nonneg t (by lia : (n : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos t hn
  have hdiv := Int.emod_add_ediv_mul t n
  have e : ((i : Int) - t) % n = ((i : Int) - t % n) % n := by
    conv => lhs; rw [← hdiv]
    have : (i : Int) - (t % n + t / n * n) = ((i : Int) - t % n) + n * (-(t / n)) := by
      rw [Int.mul_neg, Int.mul_comm]; lia
    rw [this, Int.add_mul_emod_self_left]
  unfold rollNat rollShift
  rw [e]
  generalize t % n = r at *
  split
  · have : ((i : Int) - r) % n = (i : Int) - r + n := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by lia) (by lia)
    rw [this]
    lia
  · have : ((i : Int) - r) % n = (i : Int) - r := Int.emod_eq_of_lt (by lia) (by lia)
    rw [this]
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

/-- The multi-index of the input of `rollFlat` at the multi-index `i` of the result: the position in
row-major order is shifted back by `t`, modulo the number of entries. -/
@[expose] def rollFlatIndex (s : Shape) (t : Int) (i : List Nat) : List Nat :=
  unflattenIndex s (((flatIndex s i : Int) - t) % (s.size : Int)).toNat

theorem inBounds_rollFlatIndex {s : Shape} {t : Int} {i : List Nat} (h : InBounds i s) :
    InBounds (rollFlatIndex s t i) s :=
  inBounds_unflattenIndex (Int.toNat_sub_emod_lt t (flatIndex_lt h))

namespace NDArray

variable {α : Type u} [Storage α]

theorem rollSlabs_pos_lt {P L s n k : Nat} (h : P * L = n) (hs : s ≤ L) (hk : k < n) :
    k / L * L + rollNat s L (k % L) < n := by
  have hk' : k < P * L := by rw [h]; exact hk
  have := Nat.mul_add_add_le_of_mul_le (o := rollNat s L (k % L)) (len := 1) (Nat.le_refl (P * L))
    (Nat.div_lt_of_lt_mul' hk') (by
      have := Nat.mod_lt_of_lt_mul hk'
      unfold rollNat; split <;> lia)
  lia

/-- The `P` slabs of `L` entries of `a`, each rolled by `s ≤ L` positions in row-major order: the
entry at row-major position `k` is the entry of `a` at `k / L * L + rollNat s L (k % L)`. This is the
specification; the code is `rollSlabsImpl` (`rollSlabs_eq_rollSlabsImpl`). -/
@[expose] noncomputable def rollSlabs (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size)
    (hs : s ≤ L) : NDArray α :=
  ofFn a.shape fun j hj => a.toArray[flatIndex a.shape j / L * L +
    rollNat s L (flatIndex a.shape j % L)]'(by
      rw [size_toArray]; exact rollSlabs_pos_lt h hs (flatIndex_lt hj))

/-- The code of `rollSlabs`: each slab is copied as two contiguous blocks (`Storage.rollRows`). -/
def rollSlabsImpl (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L) :
    NDArray α where
  shape := a.shape
  buf := Storage.rollRows a.buf P L s (by rw [a.size_buf, h]; exact Nat.le_refl _) hs
  size_buf := by rw [Storage.size_rollRows, h]

theorem shape_rollSlabsImpl (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L) :
    (a.rollSlabsImpl P L s h hs).shape = a.shape := by
  rfl

theorem getElem_rollSlabsImpl (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size) (hs : s ≤ L)
    (j : List Nat) (hj : InBounds j (a.rollSlabsImpl P L s h hs).shape) :
    (a.rollSlabsImpl P L s h hs)[j] = a.toArray[flatIndex a.shape j / L * L +
      rollNat s L (flatIndex a.shape j % L)]'(by
        rw [size_toArray]
        exact rollSlabs_pos_lt h hs (flatIndex_lt (by rwa [shape_rollSlabsImpl] at hj))) := by
  rw [getElem_eq_toArray]
  simp only [toArray, rollSlabsImpl, Storage.toArray_rollRows, Array.getElem_ofFn]

/-- The code of `rollSlabs` computes `rollSlabs`. -/
@[csimp] theorem rollSlabs_eq_rollSlabsImpl : @rollSlabs = @rollSlabsImpl := by
  funext α _ a P L s h hs
  refine NDArray.ext (shape_rollSlabsImpl a P L s h hs).symm fun j hj _ => ?_
  rw [getElem_rollSlabsImpl]
  simp only [rollSlabs, getElem_ofFn]

theorem rollAxisBy_inBounds {s : Shape} {k : Nat} (hk : k < s.length) {n t : Nat}
    (hn : n = s[k]) (ht : t < n) {j : List Nat} (hj : InBounds j s) :
    InBounds (j.set k (rollNat t n (j.getD k 0))) s := by
  have := hj.set (k := k) (x := rollNat t n (j.getD k 0)) (n := s[k]) (by
    rw [← hn]; exact rollNat_lt ht (by have := hj.getD_lt hk; lia))
  rwa [List.set_getElem_self] at this

/-- Rolls the axis `k` of `a`, of length `n`, by the shift `s < n`: the entry at `j` is the entry
of `a` at `j` with its coordinate `i` along `k` replaced by `rollNat s n i`. This is the
specification; the code is `rollAxisByImpl` (`rollAxisBy_eq_rollAxisByImpl`). -/
@[expose] noncomputable def rollAxisBy (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) : NDArray α :=
  a.gather a.shape (fun j => j.set k (rollNat s n (j.getD k 0)))
    fun _ hj => rollAxisBy_inBounds hk hn hs hj

/-- The code of `rollAxisBy`: each slab of the axes from `k` on is rolled by `s` times the number of
entries of the axes after `k`, as two contiguous blocks. -/
def rollAxisByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) : NDArray α :=
  a.rollSlabs (Shape.size (a.shape.take k)) (n * Shape.size (a.shape.drop (k + 1)))
    (s * Shape.size (a.shape.drop (k + 1))) (by rw [hn, size_take_mul_drop hk])
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hs))

theorem shape_rollAxisByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) : (a.rollAxisByImpl k hk n s hn hs).shape = a.shape := by
  rfl

/-- A roll by `s * B` of entries read by blocks of `B` is a roll by `s` of the blocks. -/
theorem rollNat_mul {s n x B b : Nat} (hs : s ≤ n) (hb : b < B) :
    rollNat (s * B) (n * B) (x * B + b) = rollNat s n x * B + b := by
  unfold rollNat
  by_cases h : x < s
  · have h1 : x * B + b < s * B := by
      have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      generalize x * B = u at *
      generalize s * B = v at *
      lia
    simp only [h1, h, ↓reduceIte]
    rw [Nat.add_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right B hs
    generalize x * B = u at *
    generalize s * B = v at *
    generalize n * B = w at *
    lia
  · have h1 : ¬ x * B + b < s * B := by
      have := Nat.mul_le_mul_right B (Nat.le_of_not_lt h)
      lia
    simp only [h1, h, ↓reduceIte]
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right B (Nat.le_of_not_lt h)
    generalize x * B = u at *
    generalize s * B = v at *
    lia

theorem getElem_rollAxisByImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) (j : List Nat)
    (hj : InBounds j (a.rollAxisByImpl k hk n s hn hs).shape) :
    (a.rollAxisByImpl k hk n s hn hs)[j] = a[j.set k (rollNat s n (j.getD k 0))]'(
      rollAxisBy_inBounds hk hn hs (by rwa [shape_rollAxisByImpl] at hj)) := by
  have hj' : InBounds j a.shape := by rwa [shape_rollAxisByImpl] at hj
  have hl : k < j.length := by rw [hj'.length_eq]; exact hk
  have hjk : j[k] < a.shape[k] := hj'.getElem_lt k hl
  subst hn
  have hj2 : InBounds j (a.shape.set k a.shape[k]) := by rw [List.set_getElem_self]; exact hj'
  have hb := hj2.take_drop_of_set hk
  have hB := flatIndex_lt hb.2
  have hsplit := flatIndex_eq_set hk hj'.length_eq
  simp only [rollAxisByImpl, rollSlabs, getElem_ofFn]
  rw [getElem_eq_toArray]
  congr 1
  have hr : j[k] * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1)) <
      a.shape[k] * Shape.size (a.shape.drop (k + 1)) := by
    have := Nat.mul_add_le_mul_of_lt (n := Shape.size (a.shape.drop (k + 1))) hjk
    lia
  have e1 : flatIndex a.shape j =
      flatIndex (a.shape.take k) (j.take k) * (a.shape[k] * Shape.size (a.shape.drop (k + 1))) +
        (j[k] * Shape.size (a.shape.drop (k + 1)) + flatIndex (a.shape.drop (k + 1)) (j.drop (k + 1))) := by
    rw [hsplit, Nat.add_assoc]
  rw [e1, Nat.mul_add_div_of_lt hr, Nat.mul_add_mod_of_lt hr, rollNat_mul (Nat.le_of_lt hs) hB,
    ← List.getElem_eq_getD (h := hl) 0]
  generalize rollNat s a.shape[k] j[k] = x
  conv => rhs; rw [← List.set_getElem_self (as := a.shape) hk]
  rw [flatIndex_set_set hk hj'.length_eq, Nat.add_assoc]

/-- The code of `rollAxisBy` computes `rollAxisBy`. -/
@[csimp] theorem rollAxisBy_eq_rollAxisByImpl : @rollAxisBy = @rollAxisByImpl := by
  funext α _ a k hk n s hn hs
  refine NDArray.ext (shape_rollAxisByImpl a k hk n s hn hs).symm fun j hj _ => ?_
  rw [getElem_rollAxisByImpl]
  simp only [rollAxisBy, getElem_gather]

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

@[simp] theorem shape_rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) :
    (a.rollAxis k hk t).shape = a.shape := by
  unfold rollAxis
  dsimp only
  split <;> rfl

theorem rollAxis_inBounds {a : NDArray α} {k : Nat} (hk : k < a.shape.length) {j : List Nat}
    (hj : InBounds j a.shape) {x : Nat} (hx : x < a.shape[k]'hk) : InBounds (j.set k x) a.shape := by
  have := hj.set (k := k) hx
  rwa [List.set_getElem_self] at this

theorem getElem_rollAxis (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollAxis k hk t).shape) :
    (a.rollAxis k hk t)[j] = a[j.set k (rollNat (rollShift (a.shape[k]'hk) t) (a.shape[k]'hk)
      (j[k]'(by rw [hj.length_eq, shape_rollAxis]; exact hk)))]'(by
      have hj' : InBounds j a.shape := by simpa using hj
      have hl : k < j.length := by rw [hj'.length_eq]; exact hk
      exact rollAxis_inBounds hk hj' (rollNat_lt (rollShift_lt (by
        have := hj'.getElem_lt k hl; lia) t) (hj'.getElem_lt k hl))) := by
  have hj' : InBounds j a.shape := by simpa using hj
  have hl : k < j.length := by rw [hj'.length_eq]; exact hk
  have hjk : j[k] < a.shape[k] := hj'.getElem_lt k hl
  by_cases h0 : 0 < a.shape[k]'hk ∧ rollShift (a.shape[k]'hk) t ≠ 0
  · have e : a.rollAxis k hk t = a.rollAxisBy k hk (a.shape[k]'hk) (rollShift (a.shape[k]'hk) t)
        rfl (rollShift_lt h0.1 t) := by
      unfold rollAxis; simp only [h0, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [getElem_of_eq e]
    simp only [rollAxisBy, getElem_gather]
    exact getElem_congr (by rw [← List.getElem_eq_getD (h := hl) 0]) _
  · have e : a.rollAxis k hk t = a := by unfold rollAxis; simp only [h0, ↓reduceDIte]
    rw [getElem_of_eq e]
    refine getElem_congr ?_ _
    have h0' : rollShift (a.shape[k]'hk) t = 0 := by
      by_cases hn : 0 < a.shape[k]'hk
      · exact Classical.byContradiction fun h => h0 ⟨hn, h⟩
      · lia
    simp only [h0', rollNat, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.set_getElem_self]

theorem shape_rollFrom : (ts : List Int) → (k : Nat) → (a : NDArray α) → (a.rollFrom ts k).shape = a.shape
  | [], _, _ => rfl
  | t :: ts, k, a => by
    unfold rollFrom
    dsimp only
    split
    · rw [shape_rollAxis, shape_rollFrom ts (k + 1)]
    · exact shape_rollFrom ts (k + 1) a

theorem rollFrom_inBounds {s : Shape} {ts : List Int} {k : Nat} {j : List Nat} (hj : InBounds j s) :
    InBounds (j.take k ++ rollIndex ts (s.drop k) (j.drop k)) s := by
  have hl : (j.take k).length = (s.take k).length := by simp [hj.length_eq]
  have h := hj
  rw [← List.take_append_drop k j, ← List.take_append_drop k s] at h
  have := inBounds_append (h.append_left hl) (inBounds_rollIndex (ts := ts) (h.append_right hl))
  rwa [List.take_append_drop] at this

theorem getElem_rollFrom : (ts : List Int) → (k : Nat) → (a : NDArray α) → (j : List Nat) →
    (hj : InBounds j (a.rollFrom ts k).shape) →
    (a.rollFrom ts k)[j] = a[j.take k ++ rollIndex ts (a.shape.drop k) (j.drop k)]'(
      rollFrom_inBounds (by simpa [shape_rollFrom] using hj))
  | [], k, a, j, hj => by
    have hj' : InBounds j a.shape := hj
    refine getElem_congr ?_ _
    cases hd : a.shape.drop k <;> simp [rollIndex]
  | t :: ts, k, a, j, hj => by
    have hj' : InBounds j a.shape := by simpa [shape_rollFrom] using hj
    by_cases hk : k < (a.rollFrom ts (k + 1)).shape.length
    · have e : a.rollFrom (t :: ts) k = (a.rollFrom ts (k + 1)).rollAxis k hk t := by
        rw [rollFrom.eq_2]; simp only [hk, ↓reduceDIte]
      have hk' : k < a.shape.length := by simpa [shape_rollFrom] using hk
      have hl : k < j.length := by rw [hj'.length_eq]; exact hk'
      have hjk : j[k] < a.shape[k] := hj'.getElem_lt k hl
      rw [getElem_of_eq e, getElem_rollAxis, getElem_rollFrom ts (k + 1)]
      refine getElem_congr ?_ _
      simp only [shape_rollFrom]
      rw [rollNat_rollShift t hjk, List.set_eq_take_append_cons_drop]
      simp only [hl, ↓reduceIte]
      have hA : (j.take k).length = k := by simp; lia
      have h1 : (j.take k).drop (k + 1) = [] := List.drop_eq_nil_of_le (by lia)
      have h2 : (j.take k).take (k + 1) = j.take k := List.take_of_length_le (by lia)
      rw [List.take_append, List.drop_append, hA, h1, h2, show k + 1 - k = 1 by lia,
        List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons hk']
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.nil_append, rollIndex, List.append_assoc, List.singleton_append]
    · have e : a.rollFrom (t :: ts) k = a.rollFrom ts (k + 1) := by
        rw [rollFrom.eq_2]; simp only [hk, ↓reduceDIte]
      have hk' : a.shape.length ≤ k := by simp [shape_rollFrom] at hk; lia
      rw [getElem_of_eq e, getElem_rollFrom ts (k + 1)]
      refine getElem_congr ?_ _
      rw [List.drop_eq_nil_of_le (by lia : a.shape.length ≤ k + 1),
        List.drop_eq_nil_of_le (by rw [hj'.length_eq]; lia : j.length ≤ k + 1),
        List.drop_eq_nil_of_le hk', List.drop_eq_nil_of_le (by rw [hj'.length_eq]; lia : j.length ≤ k),
        List.take_of_length_le (by rw [hj'.length_eq]; lia),
        List.take_of_length_le (by rw [hj'.length_eq]; lia)]
      cases ts <;> simp [rollIndex]

/-- Shifts the entries along each axis `k` by `shifts[k]` positions, cyclically: the entry at `j`
is the entry of `a` at `rollIndex shifts a.shape j`. This is the specification; the code is
`rollImpl` (`roll_eq_rollImpl`). -/
@[expose] noncomputable def roll (a : NDArray α) (shifts : List Int) : NDArray α :=
  a.gather a.shape (rollIndex shifts a.shape) fun _ hj => inBounds_rollIndex hj

/-- The code of `roll`: each axis with a nonzero shift is rolled in one pass (`rollFrom`), which
copies the rows of the axes after it as contiguous blocks. -/
def rollImpl (a : NDArray α) (shifts : List Int) : NDArray α :=
  a.rollFrom shifts 0

/-- The code of `roll` computes `roll`. -/
@[csimp] theorem roll_eq_rollImpl : @roll = @rollImpl := by
  funext α _ a shifts
  refine NDArray.ext (shape_rollFrom shifts 0 a).symm fun j hj _ => ?_
  simp only [rollImpl]
  rw [getElem_rollFrom]
  simp only [roll, getElem_gather]
  exact getElem_congr (by simp) _

/-- Shifts the `n` entries of `a` by `s < n` positions in row-major order, cyclically: the entry at
row-major position `i` is the entry of `a` at `rollNat s n i`. -/
def rollFlatBy (a : NDArray α) (n s : Nat) (hn : n = a.shape.size) (hs : s < n) : NDArray α :=
  a.rollSlabs 1 n s (by rw [Nat.one_mul, hn]) (Nat.le_of_lt hs)

/-- Shifts the entries by `t` positions in row-major order, cyclically, keeping the shape: NumPy's
`roll` with `axis=None`. The entry at `j` is the entry of `a` at `rollFlatIndex a.shape t j`. This is
the specification; the code is `rollFlatImpl` (`rollFlat_eq_rollFlatImpl`). -/
@[expose] noncomputable def rollFlat (a : NDArray α) (t : Int) : NDArray α :=
  a.gather a.shape (rollFlatIndex a.shape t) fun _ hj => inBounds_rollFlatIndex hj

/-- The code of `rollFlat`: two contiguous blocks are copied. -/
def rollFlatImpl (a : NDArray α) (t : Int) : NDArray α :=
  let n := a.shape.size
  if h : 0 < n then a.rollFlatBy n (rollShift n t) rfl (rollShift_lt h t) else a

theorem shape_rollFlatImpl (a : NDArray α) (t : Int) : (a.rollFlatImpl t).shape = a.shape := by
  unfold rollFlatImpl
  dsimp only
  split <;> rfl

theorem getElem_rollFlatImpl (a : NDArray α) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollFlatImpl t).shape) :
    (a.rollFlatImpl t)[j] = a[rollFlatIndex a.shape t j]'(inBounds_rollFlatIndex (s := a.shape)
      (t := t) (by rwa [shape_rollFlatImpl] at hj)) := by
  have hj' : InBounds j a.shape := by rwa [shape_rollFlatImpl] at hj
  have hk := flatIndex_lt hj'
  have hn : 0 < a.shape.size := by lia
  have e : a.rollFlatImpl t = a.rollFlatBy a.shape.size (rollShift a.shape.size t) rfl
      (rollShift_lt hn t) := by
    unfold rollFlatImpl; simp only [hn, ↓reduceDIte]
  rw [getElem_of_eq e]
  simp only [rollFlatBy, rollSlabs, getElem_ofFn]
  rw [getElem_eq_toArray]
  congr 1
  rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, rollFlatIndex,
    flatIndex_unflattenIndex (Int.toNat_sub_emod_lt t hk), rollNat_rollShift t hk]
  simp

/-- The code of `rollFlat` computes `rollFlat`. -/
@[csimp] theorem rollFlat_eq_rollFlatImpl : @rollFlat = @rollFlatImpl := by
  funext α _ a t
  refine NDArray.ext (shape_rollFlatImpl a t).symm fun j hj _ => ?_
  rw [getElem_rollFlatImpl]
  simp only [rollFlat, getElem_gather]

/-- The total shift of each of `ndim` axes, from pairs of a shift and an axis: shifts along the same
axis add up, as in NumPy. -/
@[expose] def rollShifts (ndim : Nat) (pairs : List (Int × Nat)) : List Int :=
  (List.range ndim).map fun d => ((pairs.filter (·.2 == d)).map (·.1)).sum

/-- `roll` as in NumPy. With `axis = none`, the entries are shifted in row-major order by the sum of
`shift`. Otherwise each axis is normalized, `shift` and `axis` are broadcast together (equal lengths,
or one of length `1`), and shifts along the same axis add up. Returns `none` where NumPy raises:
an axis out of range, or lengths that do not broadcast. NumPy also raises for a 0-dimensional array
with an axis argument, even an empty one. -/
@[expose] def roll? (a : NDArray α) (shift : List Int) (axis : Option (List Int)) :
    Option (NDArray α) :=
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
its destination, by increasing destination. This is the specification, which sorts with
`List.mergeSortFuel`, which the kernel evaluates; the code is `moveaxesPermImpl`
(`moveaxesPerm_eq_moveaxesPermImpl`). -/
@[expose] noncomputable def moveaxesPerm (n : Nat) (src dst : List Nat) : List Nat :=
  ((dst.zip src).mergeSortFuel (fun p q => p.1 ≤ q.1) (dst.zip src).length).foldl
    (fun order p => order.insertIdx p.1 p.2) ((List.range n).filter (· ∉ src))

/-- The code of `moveaxesPerm`: the same, sorted with `List.mergeSort`. -/
def moveaxesPermImpl (n : Nat) (src dst : List Nat) : List Nat :=
  ((dst.zip src).mergeSort fun p q => p.1 ≤ q.1).foldl (fun order p => order.insertIdx p.1 p.2)
    ((List.range n).filter (· ∉ src))

/-- The code of `moveaxesPerm` computes `moveaxesPerm`. -/
@[csimp] theorem moveaxesPerm_eq_moveaxesPermImpl : @moveaxesPerm = @moveaxesPermImpl := by
  funext n src dst
  rw [moveaxesPerm, moveaxesPermImpl, List.mergeSortFuel_eq_mergeSort _ _ _ (Nat.le_refl _)]

/-- `moveaxis` as in the array API: moves the axes `source` to the positions `destination`, both
possibly negative. Returns `none` where NumPy raises: an axis out of range or repeated, or lists of
different lengths. The result is `a.permuteDims (moveaxesPerm …)`, whose entries `getElem_permuteDims`
gives. -/
@[expose] def moveaxes? (a : NDArray α) (source destination : List Int) : Option (NDArray α) :=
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
