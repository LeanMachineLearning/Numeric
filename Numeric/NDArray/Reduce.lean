/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation

/-!
# Reductions

A reduction reduces the entries of an array along some of its axes. The reduced axes are given by a
mask: a list of booleans with one entry per axis, `true` for the reduced axes.

For an output multi-index `j`, the *fiber* of `j` is the array of the entries of `a` whose kept
coordinates are `j`, indexed by their reduced coordinates. The entry of `reduce φ a m` at `j` is `φ` of the fiber of
`j` (`getElem_reduce`). `sum` and `prod` fold the fiber in row-major order from `0` and `1`: the order
of evaluation is part of the specification, since for floating point numbers it determines the
result.

`sum`, `prod`, `max`, `min`, `all` and `any` are reductions, with the array API's arguments `axis` and
`keepdims`.
-/

@[expose] public section

universe u v

namespace Numeric

open Shape

/-! ### Masks -/

/-- The axes of `s` where the mask `m` is `false`: the kept axes. -/
def keptShape : List Bool → Shape → Shape
  | false :: m, n :: s => n :: keptShape m s
  | true :: m, _ :: s => keptShape m s
  | _, _ => []

/-- The axes of `s` where the mask `m` is `true`: the reduced axes. -/
def reducedShape : List Bool → Shape → Shape
  | false :: m, _ :: s => reducedShape m s
  | true :: m, n :: s => n :: reducedShape m s
  | _, _ => []

/-- The shape `s` with the axes where the mask `m` is `true` replaced by axes of length `1`. -/
def keepdimsShape : List Bool → Shape → Shape
  | false :: m, n :: s => n :: keepdimsShape m s
  | true :: m, _ :: s => 1 :: keepdimsShape m s
  | _, _ => []

/-- Interleaves the kept coordinates `j` and the reduced coordinates `k` into a multi-index of the
full shape, following the mask `m`. -/
def interleave : List Bool → List Nat → List Nat → List Nat
  | false :: m, j :: js, ks => j :: interleave m js ks
  | true :: m, js, k :: ks => k :: interleave m js ks
  | _, _, _ => []

/-- The kept coordinates of a multi-index of `keepdimsShape m s`. -/
def dropMasked : List Bool → List Nat → List Nat
  | false :: m, j :: js => j :: dropMasked m js
  | true :: m, _ :: js => dropMasked m js
  | _, _ => []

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
def axisMask (ndim : Nat) (axes : Option (List Int)) : Option (List Bool) :=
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
def keptStrides : List Bool → List Int → List Int
  | false :: m, c :: cs => c :: keptStrides m cs
  | true :: m, _ :: cs => keptStrides m cs
  | _, _ => []

/-- The strides of the reduced axes. -/
def reducedStrides : List Bool → List Int → List Int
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

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- The fiber of `a` over the kept coordinates `j`: the entries of `a` whose kept coordinates are
`j`, indexed by their reduced coordinates. -/
@[specialize] def fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) : NDArray α :=
  a.gatherCert (reducedShape m a.shape) (interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    (dot j (keptStrides m (cstrides a.shape))) (reducedStrides m (cstrides a.shape))
    (length_reducedStrides hm (length_cstrides _)) fun _ hk => by
      rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

@[simp] theorem shape_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) : (a.fiber m hm j hj).shape = reducedShape m a.shape := by
  simp [fiber]

@[simp] theorem getElem_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) (k : List Nat)
    (hk : InBounds k (a.fiber m hm j hj).shape) :
    (a.fiber m hm j hj)[k] = a[interleave m j k]'(inBounds_interleave hm hj (by simpa using hk)) :=
  getElem_gatherCert ..

/-- The shape of a reduction along the mask `m`. -/
def reduceShape (m : List Bool) (s : Shape) (keepdims : Bool) : Shape :=
  if keepdims then keepdimsShape m s else keptShape m s

/-- The kept coordinates of a multi-index of the shape of a reduction. -/
def reduceKept (m : List Bool) (keepdims : Bool) (j : List Nat) : List Nat :=
  if keepdims then dropMasked m j else j

theorem inBounds_reduceKept {m : List Bool} {s : Shape} {keepdims : Bool} {j : List Nat}
    (hj : InBounds j (reduceShape m s keepdims)) : InBounds (reduceKept m keepdims j) (keptShape m s) := by
  unfold reduceShape at hj
  unfold reduceKept
  split
  · rename_i h; simp only [h, ite_true] at hj; exact inBounds_dropMasked hj
  · rename_i h; simpa [h] using hj

/-- Reduces the axes of `a` where the mask `m` is `true`: the entry at `j` is `φ` of the fiber of
`j`. With `keepdims`, the reduced axes stay, with length `1`. -/
@[specialize] def reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then
    -- Fast path: when all axes are reduced, the only fiber is `a` itself.
    scalar (φ a)
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj))

theorem keptShape_all_true : {m : List Bool} → {s : Shape} → m.all id = true → keptShape m s = []
  | [], _, _ => by simp [keptShape]
  | true :: m, _ :: s, h => by simp only [keptShape]; exact keptShape_all_true (by simpa using h)
  | true :: _, [], _ => by simp [keptShape]
  | false :: _, _, h => by simp at h

theorem reducedShape_all_true : {m : List Bool} → {s : Shape} → m.length = s.length →
    m.all id = true → reducedShape m s = s
  | [], [], _, _ => rfl
  | true :: m, _ :: s, hl, h => by
    simp only [reducedShape, List.cons.injEq, true_and]
    exact reducedShape_all_true (by simpa using hl) (by simpa using h)
  | false :: _, _, _, h => by simp at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem interleave_all_true : {m : List Bool} → {k : List Nat} → m.all id = true →
    k.length = m.length → interleave m [] k = k
  | [], [], _, _ => rfl
  | true :: m, k :: ks, h, hl => by
    simp only [interleave, List.cons.injEq, true_and]
    exact interleave_all_true (by simpa using h) (by simpa using hl)
  | false :: _, _, h, _ => by simp at h
  | true :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl

/-- When every axis is reduced, the fiber of the only output index is the array itself. -/
theorem fiber_all_true (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (h : m.all id = true)
    (hj : InBounds [] (keptShape m a.shape)) : a.fiber m hm [] hj = a := by
  refine NDArray.ext (by rw [shape_fiber]; exact reducedShape_all_true hm h) fun k hk hk' => ?_
  rw [getElem_fiber]
  exact getElem_congr (interleave_all_true h (by rw [hk'.length_eq, hm]; rfl)) _

theorem fiber_congr (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) {j j' : List Nat}
    (h : j = j') (hj : InBounds j (keptShape m a.shape)) :
    a.fiber m hm j hj = a.fiber m hm j' (h ▸ hj) := by
  subst h; rfl

@[simp] theorem shape_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.reduce φ m hm keepdims).shape = reduceShape m a.shape keepdims := by
  unfold reduce
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp [scalar, full, reduceShape, h.2, keptShape_all_true h.1]
  · rfl

/-- The entry of a reduction at `j` is `φ` of the fiber of `j`. -/
theorem getElem_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduce φ m hm keepdims).shape) :
    (a.reduce φ m hm keepdims)[j] =
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_reduce] at hj))) := by
  have hj' : InBounds j (reduceShape m a.shape keepdims) := by rwa [shape_reduce] at hj
  by_cases h : (m.all id && !keepdims) = true
  · have e : a.reduce φ m hm keepdims = scalar (φ a) := by
      unfold reduce; simp only [h, ↓reduceIte]
    rw [getElem_of_eq e, getElem_scalar]
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have hk : reduceKept m keepdims j = [] := by
      have := (inBounds_reduceKept hj').length_eq
      rw [keptShape_all_true h.1] at this
      exact List.eq_nil_of_length_eq_zero this
    rw [fiber_congr a m hm hk, fiber_all_true a m hm h.1]
  · have e : a.reduce φ m hm keepdims = ofFn (reduceShape m a.shape keepdims) fun j hj =>
        φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)) := by
      unfold reduce; simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [getElem_of_eq e, getElem_ofFn]

/-- The array API's reductions: reduces with `φ` the axes `axis` (all of them if `none`), with
`keepdims`. Panics if an axis is out of range or repeated. -/
@[specialize] def reduceAxes (φ : NDArray α → β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduce φ m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

/-- `reduceAxes` is `reduce` with the mask of the axes. -/
theorem reduceAxes_eq (φ : NDArray α → β) (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.reduceAxes φ axis keepdims = a.reduce φ m (length_axisMask h) keepdims := by
  unfold reduceAxes
  split
  · rename_i m' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i h'
    rw [h] at h'
    cases h'

theorem axisMask_none (n : Nat) : axisMask n none = some (List.replicate n true) := rfl

/-- A reduction over all axes, without `keepdims`, is the 0-dimensional array of `φ a`. -/
theorem reduceAxes_none (φ : NDArray α → β) (a : NDArray α) :
    a.reduceAxes φ none false = scalar (φ a) := by
  rw [reduceAxes_eq φ a (axisMask_none a.ndim)]
  unfold reduce
  simp [List.all_replicate]

theorem fiber_affineValid (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) :
    AffineValid a (reducedShape m a.shape) (dot j (keptStrides m (cstrides a.shape)))
      (reducedStrides m (cstrides a.shape)) :=
  affineValid_of_cert a (g := interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    fun _ hk => by rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

/-- `reduce` with a left fold of `op` from `init` over each fiber, computed without building the
fibers (`reduceFold_eq`). -/
@[specialize] def reduceFold (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool := false) : NDArray β :=
  if m.all id && !keepdims then scalar (a.foldl op init)
  else
    ofFn (reduceShape m a.shape keepdims) fun j hj =>
      a.foldAffine (reducedShape m a.shape)
        (dot (reduceKept m keepdims j) (keptStrides m (cstrides a.shape)))
        (reducedStrides m (cstrides a.shape)) (length_reducedStrides hm (length_cstrides _))
        (fiber_affineValid a m hm _ (inBounds_reduceKept hj)) op init

theorem reduceFold_eq (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFold op init m hm keepdims = a.reduce (·.foldl op init) m hm keepdims := by
  unfold reduceFold reduce
  split
  · rfl
  · congr 1
    funext j hj
    rw [foldAffine_eq]
    rfl

/-- `reduceAxes` with a left fold of `op` from `init`, computed without building the fibers. -/
@[specialize] def reduceAxesFold (op : β → α → β) (init : β) (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  match h : axisMask a.ndim axis with
  | some m => a.reduceFold op init m (length_axisMask h) keepdims
  | none => panic! s!"invalid axes {axis} for an array with {a.ndim} axes"

theorem reduceAxesFold_eq (op : β → α → β) (init : β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    a.reduceAxesFold op init axis keepdims = a.reduceAxes (·.foldl op init) axis keepdims := by
  unfold reduceAxesFold reduceAxes
  split
  · rw [reduceFold_eq]
  · rfl

/-- The sum of the entries along the axes `axis` (all of them if `none`): each fiber is summed from
`0`, in row-major order (`sum_eq_reduceAxes`). As in NumPy, the sum of `[-0.0]` is `0.0`. -/
@[specialize] def sum [Add α] [Zero α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxesFold (· + ·) 0 axis keepdims

theorem sum_eq_reduceAxes [Add α] [Zero α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.sum axis keepdims = a.reduceAxes (·.foldl (· + ·) 0) axis keepdims :=
  reduceAxesFold_eq ..

/-- The product of the entries along the axes `axis` (all of them if `none`): each fiber is
multiplied from `1`, in row-major order (`prod_eq_reduceAxes`). -/
@[specialize] def prod [Mul α] [One α] (a : NDArray α) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : NDArray α :=
  a.reduceAxesFold (· * ·) 1 axis keepdims

theorem prod_eq_reduceAxes [Mul α] [One α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.prod axis keepdims = a.reduceAxes (·.foldl (· * ·) 1) axis keepdims :=
  reduceAxesFold_eq ..

/-- Whether all entries along the axes `axis` (all of them if `none`) are true. -/
def all (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxes (·.foldl (· && ·) true) axis keepdims

/-- Whether some entry along the axes `axis` (all of them if `none`) is true. -/
def any (a : NDArray Bool) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    NDArray Bool :=
  a.reduceAxes (·.foldl (· || ·) false) axis keepdims

end NDArray

end Numeric
