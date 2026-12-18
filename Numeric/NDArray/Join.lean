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
public import Numeric.NDArray.Join.Impl
import all Numeric.NDArray.Join.Impl
import Numeric.Properties.NDArray.Join.Impl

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
`*Impl` twins of `Numeric.NDArray.Join.Impl` that `@[csimp]` theorems substitute in compiled code,
copies rows as contiguous blocks (`Storage.concatRows`, `gatherAxis`, `Storage.rollRows`) or runs an
affine gather (`gatherAffine`). The index maps that the specifications and the code share are in
`Numeric.NDArray.Join.Defs`. The other functions of this file, and the modules that import it, call
the specifications.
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

namespace NDArray

variable {α : Type u} [Storage α]

/-- Concatenates the arrays `as` along `axis`: position `i` along `axis` of the result is position
`(locate ns i).2` of the array `(locate ns i).1`, where `ns` lists the lengths of the arrays along
`axis`. This is the specification; the code is `concatImpl` (`concat_eq_concatImpl`). -/
@[expose] noncomputable def concat (as : List (NDArray α)) (axis : Nat)
    (h : ConcatCompat (shapes as) axis) : NDArray α :=
  ofFn (concatShape (shapes as) axis) fun j hj =>
    (as[(locate (concatLengths (shapes as) axis) (j.getD axis 0)).1]'(concat_locate_lt h hj))[
      j.set axis (locate (concatLengths (shapes as) axis) (j.getD axis 0)).2]'(concat_inBounds h hj)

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

/-- Stacks the arrays `as`, all of shape `s`, along a new axis at position `axis`: the result at `j`
is the entry of the array `j[axis]` at `j` without its coordinate `axis`. This is the specification;
the code is `stackImpl` (`stack_eq_stackImpl`). -/
@[expose] noncomputable def stack (as : List (NDArray α)) (s : Shape) (hs : ∀ a ∈ as, a.shape = s)
    (axis : Nat) (hax : axis ≤ s.length) : NDArray α :=
  ofFn (s.insertIdx axis as.length) fun j hj =>
    (as[j.getD axis 0]'(stack_getD_lt hax hj))[j.eraseIdx axis]'(by
      rw [hs _ (List.getElem_mem _)]; exact stack_inBounds hj)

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

/-- The subarray at position `k` along `axis`, `a[:, …, :, k]`: the entry at `j` is the entry of
`a` at `j` with `k` inserted at position `axis`. This is the specification; the code is
`selectImpl` (`select_eq_selectImpl`). -/
@[expose] noncomputable def select (a : NDArray α) (axis k : Nat) (hk : k < a.shape.getD axis 0) :
    NDArray α :=
  a.gather (a.shape.eraseIdx axis) (fun j => j.insertIdx axis k) fun _ hj => select_inBounds hk hj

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

/-- Repeats `a` `reps[k]` times along each axis `k`, as NumPy's `tile`: the shape of `a` and `reps`
are first padded on the left with `1`s to the same length, and the entry at `j` is the entry of `a`
at `tileSource a.shape reps j`. This is the specification; the code is `tileImpl`
(`tile_eq_tileImpl`). -/
@[expose] noncomputable def tile (a : NDArray α) (reps : List Nat) : NDArray α :=
  a.gather (tileShape a.shape reps) (tileSource a.shape reps) fun _ hj => inBounds_tileSource hj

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

/-- Repeats each position along the axis `k` of `a` as the table `tab` says: position `i` along `k`
of the result is position `tab[i]` of `a`. This is the specification; the code is `repeatByImpl`
(`repeatBy_eq_repeatByImpl`). -/
@[expose] noncomputable def repeatBy (a : NDArray α) (k : Nat) (hk : k < a.shape.length)
    (tab : Array Nat) (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk) : NDArray α :=
  a.gather (a.shape.set k tab.size) (fun j => j.set k (tab.getD (j.getD k 0) 0))
    fun _ hj => repeatBy_inBounds hk htab hj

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
an axis out of range. This is the specification; the code is `repeatImpl?`
(`repeat?_eq_repeatImpl?`), which does not build the list of a single repetition. -/
@[expose] noncomputable def repeat? (a : NDArray α) (repeats : List Int) (axis : Option Int) :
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

theorem repeatByImpl_congr (a : NDArray α) (k : Nat) (hk : k < a.shape.length) {tab tab' : Array Nat}
    (e : tab = tab') (htab : ∀ i (hi : i < tab.size), tab[i] < a.shape[k]'hk)
    (htab' : ∀ i (hi : i < tab'.size), tab'[i] < a.shape[k]'hk) :
    a.repeatByImpl k hk tab htab = a.repeatByImpl k hk tab' htab' := by
  subst e; rfl

/-- The table of a single repetition `r` of each of `n` positions is that of `repeatConstTable`. -/
theorem repeatTable_replicate (n r : Nat) :
    repeatTable (List.replicate n r) 0 #[] = repeatConstTable n r := by
  rw [repeatTable_eq]
  rw [repeatConstTable_eq]
  apply Array.ext (by simp [List.sum_replicate_nat])
  intro i h₁ h₂
  have hi : i < n * r := by simpa [List.sum_replicate_nat] using h₁
  simp only [Array.empty_append, Array.getElem_ofFn, Nat.zero_add]
  rw [locate_replicate hi]

/-- The body of `repeat?` and of `repeatImpl?`, once the array `b` and the axis `k` are known. -/
theorem repeat?_body (b : NDArray α) (k : Nat) (repeats : List Int) :
    (let reps := if repeats.length = 1 then List.replicate (b.shape.getD k 0) (repeats.headD 0)
        else repeats
      if reps.any (· < 0) then none
      else if h : (reps.map Int.toNat).length = b.shape.getD k 0 then
        some (b.repeat k (reps.map Int.toNat) h)
      else none) =
    (match repeats with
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
        else none) := by
  rcases repeats with _ | ⟨r, _ | ⟨r2, rest⟩⟩
  · simp only [List.length_nil, Nat.zero_ne_one, ↓reduceIte, repeat_eq_repeatImpl]
  · simp only [List.length_singleton, ↓reduceIte, List.headD_cons, List.any_replicate,
      List.map_replicate, List.length_replicate, List.getD_eq_getElem?_getD]
    by_cases hneg : r < 0 ∧ b.shape[k]?.getD 0 ≠ 0
    · simp [hneg.1, hneg.2]
    · have h1 : (if b.shape[k]?.getD 0 = 0 then false else decide (r < 0)) = false := by
        by_cases hn : b.shape[k]?.getD 0 = 0
        · simp [hn]
        · have : ¬ r < 0 := fun h => hneg ⟨h, hn⟩
          simp [hn, this]
      simp only [h1, hneg, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, repeat_eq_repeatImpl,
        repeatImpl]
      by_cases hk : k < b.shape.length
      · simp only [hk, ↓reduceDIte, Option.some.injEq]
        exact repeatByImpl_congr _ _ _ (repeatTable_replicate _ _) _ _
      · simp [hk]
  · have hl : (r :: r2 :: rest).length ≠ 1 := by simp
    simp only [hl, ↓reduceIte, repeat_eq_repeatImpl]

/-- The code of `repeat?` computes `repeat?`. -/
@[csimp] theorem repeat?_eq_repeatImpl? : @repeat? = @repeatImpl? := by
  funext α _ a repeats axis
  unfold repeat? repeatImpl?
  rcases axis with _ | ax
  · exact repeat?_body _ _ _
  · by_cases hnd : a.ndim = 0
    · simp only [hnd, ↓reduceIte]
      cases normalizeAxis 1 ax
      · rfl
      · exact repeat?_body _ _ _
    · simp only [hnd, ↓reduceIte]
      cases normalizeAxis a.ndim ax
      · rfl
      · exact repeat?_body _ _ _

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

/-- Reverses the order of the entries along the axes where the mask `m` is `true`: the entry at `j`
is the entry of `a` at `flipIndex m a.shape j`. This is the specification; the code is `flipImpl`
(`flip_eq_flipImpl`). -/
@[expose] noncomputable def flip (a : NDArray α) (m : List Bool) : NDArray α :=
  a.gather a.shape (flipIndex m a.shape) fun _ hj => inBounds_flipIndex hj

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

/-- The `P` slabs of `L` entries of `a`, each rolled by `s ≤ L` positions in row-major order: the
entry at row-major position `k` is the entry of `a` at `k / L * L + rollNat s L (k % L)`. This is the
specification; the code is `rollSlabsImpl` (`rollSlabs_eq_rollSlabsImpl`). -/
@[expose] noncomputable def rollSlabs (a : NDArray α) (P L s : Nat) (h : P * L = a.shape.size)
    (hs : s ≤ L) : NDArray α :=
  ofFn a.shape fun j hj => a.toArray[flatIndex a.shape j / L * L +
    rollNat s L (flatIndex a.shape j % L)]'(by
      rw [size_toArray]; exact rollSlabs_pos_lt h hs (flatIndex_lt hj))

/-- The code of `rollSlabs` computes `rollSlabs`. -/
@[csimp] theorem rollSlabs_eq_rollSlabsImpl : @rollSlabs = @rollSlabsImpl := by
  funext α _ a P L s h hs
  refine NDArray.ext (shape_rollSlabsImpl a P L s h hs).symm fun j hj _ => ?_
  rw [getElem_rollSlabsImpl]
  simp only [rollSlabs, getElem_ofFn]

/-- Rolls the axis `k` of `a`, of length `n`, by the shift `s < n`: the entry at `j` is the entry
of `a` at `j` with its coordinate `i` along `k` replaced by `rollNat s n i`. This is the
specification; the code is `rollAxisByImpl` (`rollAxisBy_eq_rollAxisByImpl`). -/
@[expose] noncomputable def rollAxisBy (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (n s : Nat)
    (hn : n = a.shape[k]'hk) (hs : s < n) : NDArray α :=
  a.gather a.shape (fun j => j.set k (rollNat s n (j.getD k 0)))
    fun _ hj => rollAxisBy_inBounds hk hn hs hj

/-- The code of `rollAxisBy` computes `rollAxisBy`. -/
@[csimp] theorem rollAxisBy_eq_rollAxisByImpl : @rollAxisBy = @rollAxisByImpl := by
  funext α _ a k hk n s hn hs
  refine NDArray.ext (shape_rollAxisByImpl a k hk n s hn hs).symm fun j hj _ => ?_
  rw [getElem_rollAxisByImpl]
  simp only [rollAxisBy, getElem_gather]

/-- Shifts the entries along each axis `k` by `shifts[k]` positions, cyclically: the entry at `j`
is the entry of `a` at `rollIndex shifts a.shape j`. This is the specification; the code is
`rollImpl` (`roll_eq_rollImpl`). -/
@[expose] noncomputable def roll (a : NDArray α) (shifts : List Int) : NDArray α :=
  a.gather a.shape (rollIndex shifts a.shape) fun _ hj => inBounds_rollIndex hj

/-- The code of `roll` computes `roll`. -/
@[csimp] theorem roll_eq_rollImpl : @roll = @rollImpl := by
  funext α _ a shifts
  refine NDArray.ext (shape_rollFrom shifts 0 a).symm fun j hj _ => ?_
  simp only [rollImpl]
  rw [getElem_rollFrom]
  simp only [roll, getElem_gather]
  exact getElem_congr (by simp) _

/-- Shifts the entries by `t` positions in row-major order, cyclically, keeping the shape: NumPy's
`roll` with `axis=None`. The entry at `j` is the entry of `a` at `rollFlatIndex a.shape t j`. This is
the specification; the code is `rollFlatImpl` (`rollFlat_eq_rollFlatImpl`). -/
@[expose] noncomputable def rollFlat (a : NDArray α) (t : Int) : NDArray α :=
  a.gather a.shape (rollFlatIndex a.shape t) fun _ hj => inBounds_rollFlatIndex hj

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
