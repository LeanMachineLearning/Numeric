/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Storage.Reduce
public import Numeric.Properties.Storage.Reduce
public import Numeric.NDArray.Manipulation
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.Storage.Reduce
import all Numeric.NDArray.Manipulation

/-!
# Fibers of reductions

The reduced axes of a reduction are given by a mask: a list of booleans with one entry per axis,
`true` for the reduced axes. For an output multi-index `j`, the *fiber* of `j` is the array of the
entries of `a` whose kept coordinates are `j`, indexed by their reduced coordinates
(`NDArray.fiber`). The reductions of `Numeric.NDArray.Reduce` are specified by their fibers. `fiber`
is a specification, a gather; its code `fiberImpl` reads the entries at affine positions of the
buffer of `a` (`fiber_eq_fiberImpl`).

When the reduced axes are consecutive (`blockMask`), the entries of `a` form `outer` blocks of `n`
slices of `inner` entries, and the fiber of the output entry `o * inner + i` is the entry `i` of
the slices of block `o`: `NDArray.reduceBlockWith` reduces the fibers with `Storage.reduceBlock`,
reading the buffer of `a` in order, without building them. Their properties are in
`Numeric.Properties.NDArray.Fiber`.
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
`j`, indexed by their reduced coordinates, so that the entry at `k` is the entry of `a` at
`interleave m j k`. This is the specification; the code is `fiberImpl` (`fiber_eq_fiberImpl`). -/
@[expose] noncomputable def fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) : NDArray α :=
  a.gather (reducedShape m a.shape) (interleave m j) fun _ hk => inBounds_interleave hm hj hk

/-- `fiber` as an affine gather: the position of the entry at `k` is
`dot j keptStrides + dot k reducedStrides` (`dot_interleave`). -/
@[specialize] def fiberImpl (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) : NDArray α :=
  a.gatherCert (reducedShape m a.shape) (interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    (dot j (keptStrides m (cstrides a.shape))) (reducedStrides m (cstrides a.shape))
    (length_reducedStrides hm (length_cstrides _)) fun _ hk => by
      rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

/-- The code of `fiber` computes `fiber`. -/
@[csimp] theorem fiber_eq_fiberImpl : @fiber = @fiberImpl := by
  funext α _ a m hm j hj
  apply NDArray.ext (by
    simp only [fiber, fiberImpl, gather, shape_ofFn]; exact (shape_gatherCert ..).symm)
  intro k _ _
  simp only [fiber, fiberImpl, gather, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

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

end NDArray

end Numeric
