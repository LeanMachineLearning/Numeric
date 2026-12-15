/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.NDArray.Reduce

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

@[expose] public section

universe u

namespace Numeric

open Shape

/-- The value of `x`, or a panic with the message `msg` if it is `none`: the `!` versions of the
operations. -/
@[inline] def getOrPanic {β : Type u} [Inhabited β] (x : Option β) (msg : String) : β :=
  match x with
  | some b => b
  | none => panic! msg

/-! ### Multi-indices -/

theorem InBounds.getD_lt {i : List Nat} {s : Shape} (h : InBounds i s) {k : Nat} (hk : k < s.length) :
    i.getD k 0 < s[k] := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by lia), Option.getD_some]
  exact h.getElem_lt k (by lia)

/-- Replacing a coordinate by a position below `n` gives a valid multi-index of the shape whose
length along that axis is `n`. -/
theorem InBounds.set : {i : List Nat} → {s : Shape} → InBounds i s → {k x n : Nat} → x < n →
    InBounds (i.set k x) (s.set k n)
  | [], [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, h, 0, _, _, hx => ⟨hx, h.2⟩
  | _ :: _, _ :: _, h, _ + 1, _, _, hx => ⟨h.1, InBounds.set h.2 hx⟩
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim

theorem InBounds.set_set {i : List Nat} {s : Shape} {k m x n : Nat} (h : InBounds i (s.set k m))
    (hx : x < n) : InBounds (i.set k x) (s.set k n) := by
  have := h.set (k := k) hx
  rwa [List.set_set] at this

theorem InBounds.eraseIdx : {i : List Nat} → {s : Shape} → InBounds i s → (k : Nat) →
    InBounds (i.eraseIdx k) (s.eraseIdx k)
  | [], [], _, _ => by simp
  | _ :: _, _ :: _, h, 0 => by simpa using h.2
  | _ :: _, _ :: _, h, k + 1 => by simpa using ⟨h.1, InBounds.eraseIdx h.2 k⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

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

/-- Replacing a coordinate is removing it and inserting the new one. -/
theorem eraseIdx_insertIdx_eq_set {β : Type u} {j : List β} {axis : Nat} (h : axis < j.length) (x : β) :
    (j.eraseIdx axis).insertIdx axis x = j.set axis x := by
  apply List.ext_getElem
  · simp [List.length_insertIdx, List.length_eraseIdx_of_lt h]; lia
  · intro k h1 h2
    simp only [List.getElem_insertIdx, List.getElem_eraseIdx, List.getElem_set]
    split
    · split
      · lia
      · rfl
    · split
      · rename_i h3 h4; simp only [h4, ↓reduceIte]
      · split
        · lia
        · split
          · lia
          · congr 1; lia

/-! ### Locating a position in a concatenation -/

/-- `locate ns i`: position `i` of the concatenation of pieces of lengths `ns` is position
`(locate ns i).2` of the piece `(locate ns i).1` (see `locate_spec`). -/
def locate : List Nat → Nat → Nat × Nat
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

/-- Position `i` of the concatenation is position `(locate ns i).2` of piece `(locate ns i).1`. -/
theorem locate_spec : {ns : List Nat} → {i : Nat} → i < ns.sum →
    (ns.take (locate ns i).1).sum + (locate ns i).2 = i
  | [], _, h => by simp at h
  | n :: ns, i, h => by
    by_cases hi : i < n
    · simp [locate, hi]
    · simp only [locate, hi, ↓reduceIte, List.take_succ_cons, List.sum_cons]
      have := locate_spec (ns := ns) (i := i - n) (by simp at h; lia)
      lia

/-! ### Concatenation -/

/-- The shapes `shapes` can be concatenated along `axis`: there is at least one, the first one has
more than `axis` axes, and all of them agree with the first one outside `axis`. -/
def ConcatCompat : List Shape → Nat → Prop
  | [], _ => False
  | s :: rest, axis => axis < s.length ∧ ∀ t ∈ rest, t.set axis 0 = s.set axis 0

instance : (shapes : List Shape) → (axis : Nat) → Decidable (ConcatCompat shapes axis)
  | [], _ => isFalse nofun
  | _ :: _, _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The lengths along `axis` of the shapes `shapes`. -/
def concatLengths (shapes : List Shape) (axis : Nat) : List Nat := shapes.map (·.getD axis 0)

/-- The shape of the concatenation along `axis` of arrays of shapes `shapes`. -/
def concatShape (shapes : List Shape) (axis : Nat) : Shape :=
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

/-- Concatenates the arrays `as` along `axis`. Position `i` along `axis` of the result is position
`(locate ns i).2` of the array `(locate ns i).1`, where `ns` lists the lengths of the arrays along
`axis`. -/
def concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) : NDArray α :=
  ofFn (concatShape (shapes as) axis) fun j hj =>
    (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h hj))[
      j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h hj)

@[simp] theorem shape_concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis) :
    (concat as axis h).shape = concatShape (shapes as) axis := rfl

@[simp] theorem getElem_concat (as : List (NDArray α)) (axis : Nat) (h : ConcatCompat (shapes as) axis)
    (j : List Nat) (hj : InBounds j (concat as axis h).shape) :
    (concat as axis h)[j] =
      (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h hj))[
        j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h hj) := by
  simp [concat]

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

/-- `concat?` with an axis succeeds exactly when the axis is valid for the first array and the shapes
are compatible along it. -/
theorem concat?_some_eq {as : List (NDArray α)} {ax : Int} {k : Nat}
    (hk : normalizeAxis ((as.headD default).ndim) ax = some k) (h : ConcatCompat (shapes as) k) :
    concat? as (some ax) = some (concat as k h) := by
  cases as with
  | nil => exact h.elim
  | cons a rest =>
    simp only [List.headD_cons] at hk
    simp only [concat?, hk, h, ↓reduceDIte]

theorem concat?_none_eq {as : List (NDArray α)} (h : as ≠ []) :
    concat? as none = some (concatFlat as h) := by
  cases as with
  | nil => exact absurd rfl h
  | cons a rest => rfl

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

/-- Stacks the arrays `as`, all of shape `s`, along a new axis at position `axis`: the result at `j`
is the entry of the array `j[axis]` at `j` without its coordinate `axis`. -/
def stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s) (axis : Nat)
    (hax : axis ≤ s.length) : NDArray α :=
  ofFn (s.insertIdx axis as.length) fun j hj =>
    (as[j.getD axis 0]'(stack_getD_lt hax hj))[j.eraseIdx axis]'(by
      rw [hs _ (List.getElem_mem _)]; exact stack_inBounds hj)

@[simp] theorem shape_stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) :
    (stack as s hs axis hax).shape = s.insertIdx axis as.length := rfl

@[simp] theorem getElem_stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) (j : List Nat) (hj : InBounds j (stack as s hs axis hax).shape) :
    (stack as s hs axis hax)[j] =
      (as[j.getD axis 0]'(stack_getD_lt hax hj))[j.eraseIdx axis]'(by
        rw [hs _ (List.getElem_mem _)]; exact stack_inBounds hj) := by
  simp [stack]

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

/-- `stack?` succeeds on arrays of the same shape with a valid axis. -/
theorem stack?_eq {a : NDArray α} {rest : List (NDArray α)} {axis : Int} {k : Nat}
    (hs : ∀ b ∈ a :: rest, b.shape = a.shape) (hk : normalizeAxis (a.ndim + 1) axis = some k) :
    stack? (a :: rest) axis = some (stack (a :: rest) a.shape hs k (stack_axis_le hk)) := by
  simp only [stack?]
  split
  · split
    · rename_i h; rw [hk] at h; cases h
    · rename_i k' h; rw [hk] at h; cases h; rfl
  · contradiction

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

/-- The subarray at position `k` along `axis`, `a[:, …, :, k]`: the entry at `j` is the entry of
`a` at `j` with `k` inserted at position `axis`. -/
def select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) : NDArray α :=
  a.gather (a.shape.eraseIdx axis) (fun j => j.insertIdx axis k) fun _ hj => select_inBounds hk hj

@[simp] theorem shape_select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) :
    (a.select axis k hk).shape = a.shape.eraseIdx axis := rfl

@[simp] theorem getElem_select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0)
    (j : List Nat) (hj : InBounds j (a.select axis k hk).shape) :
    (a.select axis k hk)[j] = a[j.insertIdx axis k]'(select_inBounds hk hj) :=
  getElem_gather a _ _ _ j hj

/-- Splits `a` along `axis` into the list of its subarrays `a.select axis k`, as the array API's
`unstack`. -/
def unstack (a : NDArray α) (axis : Nat) : List (NDArray α) :=
  List.ofFn fun k : Fin (a.shape.getD axis 0) => a.select axis k k.2

@[simp] theorem length_unstack (a : NDArray α) (axis : Nat) :
    (a.unstack axis).length = a.shape.getD axis 0 := by
  simp [unstack]

@[simp] theorem getElem_unstack (a : NDArray α) (axis k : Nat) (hk : k < (a.unstack axis).length) :
    (a.unstack axis)[k] = a.select axis k (by simpa using hk) := by
  simp [unstack]

/-- `unstack` as in the array API, with a possibly negative axis. Returns `none` for an axis out of
range, in particular for 0-dimensional arrays, as NumPy. -/
def unstack? (a : NDArray α) (axis : Int) : Option (List (NDArray α)) :=
  (normalizeAxis a.ndim axis).map a.unstack

theorem unstack?_eq {a : NDArray α} {axis : Int} {k : Nat} (hk : normalizeAxis a.ndim axis = some k) :
    a.unstack? axis = some (a.unstack k) := by
  simp [unstack?, hk]

/-- `unstack` as in the array API. Panics where NumPy raises. -/
def unstack! (a : NDArray α) (axis : Int := 0) : List (NDArray α) :=
  getOrPanic (a.unstack? axis) "unstack: axis out of range"

theorem shape_of_mem_unstack {a : NDArray α} {axis : Nat} :
    ∀ b ∈ a.unstack axis, b.shape = a.shape.eraseIdx axis := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
  simp

/-- Stacking the subarrays of `a` along `axis` gives `a` back. -/
theorem stack_unstack (a : NDArray α) (axis : Nat) (hax : axis < a.ndim) :
    stack (a.unstack axis) (a.shape.eraseIdx axis) shape_of_mem_unstack axis
      (by have : axis < a.shape.length := hax; rw [List.length_eraseIdx_of_lt this]; lia) = a := by
  have hax' : axis < a.shape.length := hax
  have hs : (a.shape.eraseIdx axis).insertIdx axis (a.unstack axis).length = a.shape := by
    rw [length_unstack, eraseIdx_insertIdx_eq_set hax', List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hax', Option.getD_some, List.set_getElem_self]
  refine NDArray.ext hs fun j h1 h2 => ?_
  have hlen : axis < j.length := by rw [h2.length_eq]; exact hax'
  rw [getElem_stack]
  simp only [getElem_unstack, getElem_select]
  exact getElem_congr (by rw [eraseIdx_insertIdx_eq_set hlen, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, Option.getD_some, List.set_getElem_self]) _

end NDArray

/-! ### Tiling -/

/-- The shape of `tile`: the shape and the repetitions, padded on the left with `1`s to the same
length, multiplied axis by axis. -/
def tileShape (s : Shape) (reps : List Nat) : Shape :=
  List.zipWith (· * ·) (padLeft s reps.length) (padLeft reps s.length)

/-- The multi-index of the input of `tile` at the multi-index `j` of the result: each coordinate
modulo the length of its axis, without the coordinates of the axes added by the padding. -/
def tileSource (s : Shape) (reps : List Nat) (j : List Nat) : List Nat :=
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

namespace NDArray

variable {α : Type u} [Storage α]

/-- Repeats `a` `reps[k]` times along each axis `k`, as NumPy's `tile`: the shape of `a` and `reps`
are first padded on the left with `1`s to the same length. -/
def tile (a : NDArray α) (reps : List Nat) : NDArray α :=
  a.gather (tileShape a.shape reps) (tileSource a.shape reps) fun _ hj => inBounds_tileSource hj

@[simp] theorem shape_tile (a : NDArray α) (reps : List Nat) :
    (a.tile reps).shape = tileShape a.shape reps := rfl

@[simp] theorem getElem_tile (a : NDArray α) (reps : List Nat) (j : List Nat)
    (hj : InBounds j (a.tile reps).shape) :
    (a.tile reps)[j] = a[tileSource a.shape reps j]'(inBounds_tileSource hj) :=
  getElem_gather a _ _ _ j hj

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

/-- `tile?` succeeds on nonnegative repetitions. -/
theorem tile?_eq {a : NDArray α} {reps : List Int} (h : ∀ r ∈ reps, 0 ≤ r) :
    a.tile? reps = some (a.tile (reps.map Int.toNat)) := by
  have hany : ((List.zip (padLeft a.shape reps.length)
      (List.replicate (a.shape.length - reps.length) false ++ reps.map fun k => decide (k < 0))).any
        fun (n, neg) => neg && (n != 0 || a.shape.size != 0)) = false := by
    rw [List.any_eq_false]
    rintro ⟨n, neg⟩ hp
    have hneg := (List.of_mem_zip hp).2
    simp only [List.mem_append, List.mem_replicate, List.mem_map] at hneg
    rcases hneg with ⟨-, rfl⟩ | ⟨r, hr, rfl⟩
    · simp
    · have := h r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro; lia
  simp only [tile?, hany, Bool.false_eq_true, ↓reduceIte]

/-- `tile` with integer repetitions, as NumPy. Panics where NumPy raises. -/
def tile! (a : NDArray α) (reps : List Int) : NDArray α :=
  getOrPanic (a.tile? reps) "tile: negative repetitions"

end NDArray

/-! ### Repeating entries -/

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

/-- Repeats each position `k` along `axis` `repeats[k]` times, as the array API's `repeat`: position
`i` along `axis` of the result is position `(locate repeats i).1` of `a`. -/
def «repeat» (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) : NDArray α :=
  a.gather (a.shape.set axis repeats.sum) (fun j => j.set axis (locate repeats (j.getD axis 0)).1)
    fun _ hj => repeat_inBounds h hj

@[simp] theorem shape_repeat (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) :
    (a.repeat axis repeats h).shape = a.shape.set axis repeats.sum := rfl

@[simp] theorem getElem_repeat (a : NDArray α) (axis : Nat) (repeats : List Nat)
    (h : repeats.length = a.shape.getD axis 0) (j : List Nat) (hj : InBounds j (a.repeat axis repeats h).shape) :
    (a.repeat axis repeats h)[j] = a[j.set axis (locate repeats (j.getD axis 0)).1]'(repeat_inBounds h hj) :=
  getElem_gather a _ _ _ j hj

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

/-- `repeat?` succeeds along a valid axis of an array with axes, with one nonnegative repetition per
position along the axis. -/
theorem repeat?_eq {a : NDArray α} {repeats : List Int} {ax : Int} {k : Nat} (hnd : a.ndim ≠ 0)
    (hk : normalizeAxis a.ndim ax = some k) (hpos : ∀ r ∈ repeats, 0 ≤ r)
    (hlen : (repeats.map Int.toNat).length = a.shape.getD k 0) :
    a.repeat? repeats (some ax) = some (a.repeat k (repeats.map Int.toNat) hlen) := by
  have hreps : (if repeats.length = 1 then List.replicate (a.shape.getD k 0) (repeats.headD 0)
      else repeats) = repeats := by
    split
    · rename_i h1
      match repeats, h1 with
      | [r], _ =>
        simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hlen
        rw [← hlen]; rfl
    · rfl
  have hany : (repeats.any fun x => decide (x < 0)) = false := by
    rw [List.any_eq_false]
    intro x hx
    have := hpos x hx
    simp only [decide_eq_true_eq]
    lia
  simp only [repeat?, hnd, ↓reduceIte, hk, Option.map_some, hreps, hany, Bool.false_eq_true, hlen,
    ↓reduceDIte]

/-- `repeat` as in the array API. Panics where NumPy raises. -/
def repeat! (a : NDArray α) (repeats : List Int) (axis : Option Int := none) : NDArray α :=
  getOrPanic (a.repeat? repeats axis) "repeat: invalid repetitions or axis"

end NDArray

/-! ### Removing axes of length one -/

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
the entry of `a` at `j` with `0`s inserted at the removed axes. -/
def squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) : NDArray α :=
  a.gather (keptShape m a.shape) (fun j => interleave m j (List.replicate (reducedShape m a.shape).length 0))
    fun _ hj => squeeze_inBounds hm h1 hj

@[simp] theorem shape_squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) : (a.squeeze m hm h1).shape = keptShape m a.shape :=
  rfl

@[simp] theorem getElem_squeeze (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) (j : List Nat) (hj : InBounds j (a.squeeze m hm h1).shape) :
    (a.squeeze m hm h1)[j] =
      a[interleave m j (List.replicate (reducedShape m a.shape).length 0)]'(squeeze_inBounds hm h1 hj) :=
  getElem_gather a _ _ _ j hj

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

/-- `squeeze?` succeeds on valid axes of length `1`. -/
theorem squeeze?_eq {a : NDArray α} {axes : List Int} {m : List Bool}
    (hm : axisMask a.ndim (some axes) = some m) (h1 : ∀ n ∈ reducedShape m a.shape, n = 1) :
    a.squeeze? (some axes) = some (a.squeeze m (length_axisMask hm) h1) := by
  simp only [squeeze?]
  split
  · rename_i h; rw [hm] at h; cases h
  · rename_i m' h
    rw [hm] at h
    cases h
    split
    · rfl
    · contradiction

/-- `squeeze` as in NumPy. Panics where NumPy raises. -/
def squeeze! (a : NDArray α) (axis : Option (List Int) := none) : NDArray α :=
  getOrPanic (a.squeeze? axis) "squeeze: invalid axes"

end NDArray

/-! ### Reversing axes -/

/-- The multi-index of the input of `flip` at the multi-index `i` of the result: the coordinates
along the axes where the mask is `true` are reversed. -/
def flipIndex : List Bool → Shape → List Nat → List Nat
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

theorem flipIndex_flipIndex : {m : List Bool} → {s : Shape} → {i : List Nat} → InBounds i s →
    flipIndex m s (flipIndex m s i) = i
  | b :: m, n :: s, i :: is, h => by
    simp only [flipIndex, List.cons.injEq]
    refine ⟨?_, flipIndex_flipIndex h.2⟩
    have := h.1
    split <;> lia
  | [], _, _, _ => by simp [flipIndex]
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], h => h.elim
  | _ :: _, [], _ :: _, h => h.elim

namespace NDArray

variable {α : Type u} [Storage α]

/-- Reverses the order of the entries along the axes where the mask `m` is `true`. -/
def flip (a : NDArray α) (m : List Bool) : NDArray α :=
  a.gather a.shape (flipIndex m a.shape) fun _ hj => inBounds_flipIndex hj

@[simp] theorem shape_flip (a : NDArray α) (m : List Bool) : (a.flip m).shape = a.shape := rfl

@[simp] theorem getElem_flip (a : NDArray α) (m : List Bool) (j : List Nat)
    (hj : InBounds j (a.flip m).shape) :
    (a.flip m)[j] = a[flipIndex m a.shape j]'(inBounds_flipIndex hj) :=
  getElem_gather a _ _ _ j hj

/-- Flipping twice along the same axes gives the array back. -/
@[simp] theorem flip_flip (a : NDArray α) (m : List Bool) : (a.flip m).flip m = a := by
  ext j hj
  · rfl
  · simp only [getElem_flip, shape_flip]
    exact getElem_congr (flipIndex_flipIndex hj) _

/-- `flip` as in the array API: reverses the axes `axis`, possibly negative, or all axes if `axis` is
`none`. Returns `none` for an axis out of range or repeated, as NumPy. -/
def flip? (a : NDArray α) (axis : Option (List Int)) : Option (NDArray α) :=
  (axisMask a.ndim axis).map a.flip

theorem flip?_eq {a : NDArray α} {axis : Option (List Int)} {m : List Bool}
    (hm : axisMask a.ndim axis = some m) : a.flip? axis = some (a.flip m) := by
  simp [flip?, hm]

/-- `flip` as in the array API. Panics where NumPy raises. -/
def flip! (a : NDArray α) (axis : Option (List Int) := none) : NDArray α :=
  getOrPanic (a.flip? axis) "flip: invalid axes"

end NDArray

/-! ### Rolling -/

/-- The multi-index of the input of `roll` at the multi-index `i` of the result: along axis `k`, the
coordinate is shifted back by `shifts[k]`, modulo the length of the axis. Missing shifts are `0`. -/
def rollIndex : List Int → Shape → List Nat → List Nat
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

/-- The multi-index of the input of `rollFlat` at the multi-index `i` of the result: the position in
row-major order is shifted back by `t`, modulo the number of entries. -/
def rollFlatIndex (s : Shape) (t : Int) (i : List Nat) : List Nat :=
  unflattenIndex s (((flatIndex s i : Int) - t) % (s.size : Int)).toNat

theorem inBounds_rollFlatIndex {s : Shape} {t : Int} {i : List Nat} (h : InBounds i s) :
    InBounds (rollFlatIndex s t i) s :=
  inBounds_unflattenIndex (roll_lt t (flatIndex_lt h))

namespace NDArray

variable {α : Type u} [Storage α]

/-- Shifts the entries along each axis `k` by `shifts[k]` positions, cyclically: the entry at `j`
is the entry of `a` at `rollIndex shifts a.shape j`. -/
def roll (a : NDArray α) (shifts : List Int) : NDArray α :=
  a.gather a.shape (rollIndex shifts a.shape) fun _ hj => inBounds_rollIndex hj

@[simp] theorem shape_roll (a : NDArray α) (shifts : List Int) : (a.roll shifts).shape = a.shape := rfl

@[simp] theorem getElem_roll (a : NDArray α) (shifts : List Int) (j : List Nat)
    (hj : InBounds j (a.roll shifts).shape) :
    (a.roll shifts)[j] = a[rollIndex shifts a.shape j]'(inBounds_rollIndex hj) :=
  getElem_gather a _ _ _ j hj

/-- Shifts the entries by `t` positions in row-major order, cyclically, keeping the shape: NumPy's
`roll` with `axis=None`. -/
def rollFlat (a : NDArray α) (t : Int) : NDArray α :=
  a.gather a.shape (rollFlatIndex a.shape t) fun _ hj => inBounds_rollFlatIndex hj

@[simp] theorem shape_rollFlat (a : NDArray α) (t : Int) : (a.rollFlat t).shape = a.shape := rfl

@[simp] theorem getElem_rollFlat (a : NDArray α) (t : Int) (j : List Nat)
    (hj : InBounds j (a.rollFlat t).shape) :
    (a.rollFlat t)[j] = a[rollFlatIndex a.shape t j]'(inBounds_rollFlatIndex hj) :=
  getElem_gather a _ _ _ j hj

/-- The total shift of each of `ndim` axes, from pairs of a shift and an axis: shifts along the same
axis add up, as in NumPy. -/
def rollShifts (ndim : Nat) (pairs : List (Int × Nat)) : List Int :=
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

theorem roll?_none (a : NDArray α) (shift : List Int) : a.roll? shift none = some (a.rollFlat shift.sum) :=
  rfl

/-- `roll?` succeeds on valid axes with one shift each. -/
theorem roll?_eq {a : NDArray α} {shift axes : List Int} {ks : List Nat} (hnd : a.ndim ≠ 0)
    (hks : axes.mapM (normalizeAxis a.ndim) = some ks) (hlen : shift.length = ks.length) :
    a.roll? shift (some axes) = some (a.roll (rollShifts a.ndim (shift.zip ks))) := by
  simp only [roll?, hks, hlen, ↓reduceIte, hnd]

/-- `roll` as in NumPy. Panics where NumPy raises. -/
def roll! (a : NDArray α) (shift : List Int) (axis : Option (List Int) := none) : NDArray α :=
  getOrPanic (a.roll? shift axis) "roll: invalid shift or axes"

/-! ### Moving axes -/

/-- The permutation of `n` axes that moves the axes `src` to the positions `dst`, keeping the other
axes in order, computed as NumPy does: the other axes in order, then each axis of `src` inserted at
its destination, by increasing destination. -/
def moveaxesPerm (n : Nat) (src dst : List Nat) : List Nat :=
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

/-- On valid axes, `moveaxes?` is `permuteDims?` with the permutation of NumPy's `moveaxis`. -/
theorem moveaxes?_eq {a : NDArray α} {source destination : List Int} {src dst : List Nat}
    (hs : source.mapM (normalizeAxis a.ndim) = some src)
    (hd : destination.mapM (normalizeAxis a.ndim) = some dst)
    (h : src.Nodup ∧ dst.Nodup ∧ src.length = dst.length) :
    a.moveaxes? source destination = a.permuteDims? (moveaxesPerm a.ndim src dst) := by
  simp only [moveaxes?, hs, hd, h, and_self, ↓reduceIte]

/-- `moveaxis` as in the array API. Panics where NumPy raises. -/
def moveaxes! (a : NDArray α) (source destination : List Int) : NDArray α :=
  getOrPanic (a.moveaxes? source destination) "moveaxis: invalid axes"

end NDArray

end Numeric
