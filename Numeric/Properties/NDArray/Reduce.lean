/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Properties.NDArray.Fiber
import all Numeric.NDArray.Fiber
public import Numeric.ForLean.Fold
public import Numeric.NDArray.Reduce
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Reduce.Impl
public import Numeric.Properties.Pairwise
import all Numeric.Pairwise
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Reduce`

The theorems about the definitions of `Numeric.NDArray.Reduce`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Reduce`.

* `shape_reduce`, `getElem_reduce`: the entry of a reduction at `j` is the function of the fiber of
  `j`; `reduceAxes_eq`, `reduceFold_eq`, `reduceFoldFirst_eq` reduce the other forms to it.
* `prod`, `all`, `any`: `shape_prod`, `getElem_prod` (the product of the fiber from `1` in row-major
  order), `shape_all`, `getElem_all` (all the entries of the fiber are true), `shape_any`,
  `getElem_any`.
* With a conversion (`dtype`): `shape_prodMap`, `getElem_prodMap`, `prodMap?_eq`,
  `isSome_prodMap?`, `prodMap_eq_prod_map`.
* The kernel of the sums: `reduceRuns_eq` (each fiber summed in NumPy's order, `sumRuns`), with
  `runLength_blockMask`.
-/

public section

universe u v w

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

@[simp] theorem shape_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.reduce φ m hm keepdims).shape = reduceShape m a.shape keepdims := by
  simp [reduce]

/-- The entry of a reduction at `j` is `φ` of the fiber of `j`. -/
theorem getElem_reduce (φ : NDArray α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.reduce φ m hm keepdims).shape) :
    (a.reduce φ m hm keepdims)[j] =
      φ (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept (by rwa [shape_reduce] at hj))) := by
  simp only [reduce, getElem_ofFn]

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

/-- Without axes, the reduction is along all of them. -/
theorem axisMask_none (n : Nat) : axisMask n none = some (List.replicate n true) := by rfl

/-- A reduction over all axes, without `keepdims`, is the 0-dimensional array of `φ a`. -/
theorem reduceAxes_none (φ : NDArray α → β) (a : NDArray α) :
    a.reduceAxes φ none false = scalar (φ a) := by
  rw [reduceAxes_eq φ a (axisMask_none a.ndim), reduce_eq_reduceImpl]
  unfold reduceImpl
  simp [List.all_replicate]

/-- `reduceFold` folds each fiber in row-major order. -/
theorem reduceFold_eq (op : β → α → β) (init : β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFold op init m hm keepdims = a.reduce (·.foldl op init) m hm keepdims := by
  simp only [reduceFold, foldl_eq, toList, Array.foldl_toList]

/-- `reduceFoldFirst` folds each fiber from its first entry, in row-major order. -/
theorem reduceFoldFirst_eq (f : α → α → α) (init : α) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFoldFirst f init m hm keepdims = a.reduce (·.foldFirst f init) m hm keepdims := by
  simp only [reduceFoldFirst, foldFirst_eq_foldFirstList]

/-- `reduceAxesFold` reduces each fiber with a fold of its entries in row-major order. -/
theorem reduceAxesFold_eq (op : β → α → β) (init : β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) :
    a.reduceAxesFold op init axis keepdims = a.reduceAxes (·.foldl op init) axis keepdims := by
  unfold reduceAxesFold reduceAxes
  split
  · rw [reduceFold_eq]
  · rfl

/-- `prod` reduces each fiber with the product of its entries from `1`, in row-major order. -/
theorem prod_eq_reduceAxes [Mul α] [One α] (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : a.prod axis keepdims = a.reduceAxes (·.foldl (· * ·) 1) axis keepdims :=
  reduceAxesFold_eq ..

/-! ### The kernel of the sums

`reduceRuns` sums each fiber in NumPy's order (`reduceRuns_eq`): the code of the sums of
`Numeric.NDArray.Sum` and of `mean` and `var`. -/

section Sums

theorem runLengthRev_replicate_false_append : ∀ {d : Nat} {t : Shape} (m : List Bool) (s : Shape),
    t.length = d → runLengthRev (List.replicate d false ++ m) (t ++ s) =
      if Shape.size t = 1 then runLengthRev m s else 1
  | 0, [], m, s, _ => by simp
  | d + 1, x :: t, m, s, h => by
    rw [List.replicate_succ, List.cons_append, List.cons_append, size_cons]
    by_cases hx : x = 1
    · subst hx
      rw [runLengthRev, runLengthRev_replicate_false_append m s (by simpa using h), Nat.one_mul]
    · have : x * Shape.size t ≠ 1 := fun e => hx (Nat.eq_one_of_mul_eq_one_right e)
      simp only [this, ↓reduceIte]
      unfold runLengthRev
      split <;> simp_all
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h

theorem runLengthRev_replicate_true_append : ∀ {c : Nat} {u : Shape} (m : List Bool) (s : Shape),
    u.length = c → runLengthRev (List.replicate c true ++ m) (u ++ s) = Shape.size u * runLengthRev m s
  | 0, [], m, s, _ => by simp
  | c + 1, x :: u, m, s, h => by
    rw [List.replicate_succ, List.cons_append, List.cons_append, runLengthRev,
      runLengthRev_replicate_true_append m s (by simpa using h), size_cons, Nat.mul_assoc]
  | 0, _ :: _, _, _, h => by simp at h
  | _ + 1, [], _, _, h => by simp at h

theorem size_reverse (s : Shape) : Shape.size s.reverse = Shape.size s := List.prod_reverse s

/-- Along a block of axes, NumPy sums the fibers pairwise as one run when the axes after the block
have length `1`, and adds their entries one by one otherwise. -/
theorem runLength_blockMask {p c d : Nat} {s : Shape} (h : p + c + d = s.length) :
    runLength (blockMask p c d) s = if blockInner s p c = 1 then blockMid s p c else 1 := by
  have e : s.reverse = (s.drop (p + c)).reverse ++ (((s.drop p).take c).reverse ++
      (s.take p).reverse) := by
    conv => lhs; rw [eq_append_block s p c]
    simp [List.append_assoc]
  unfold runLength blockMask
  rw [e]
  simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
  rw [runLengthRev_replicate_false_append _ _ (by simp; lia),
    runLengthRev_replicate_true_append _ _ (by simp; lia)]
  have hf : runLengthRev (List.replicate p false) (s.take p).reverse = 1 := by
    have := runLengthRev_replicate_false_append (d := p) (t := (s.take p).reverse) [] []
      (by simp; lia)
    simp only [List.append_nil] at this
    rw [this]
    split <;> rfl
  rw [hf, Nat.mul_one, size_reverse, size_reverse]
  rfl

variable [Add β] [Zero β] [PairwiseSumOps β]

omit [Storage β] [PairwiseSumOps β] [Zero β] [Add β] in
theorem toList_map_eq_rangeList (f : α → β) (x : NDArray α) :
    x.toList.map f = Storage.rangeList f x.buf 0 (Storage.size x.buf) (by lia) :=
  List.ext_getElem (by simp [toList, toArray, Storage.size_eq]) fun i h₁ h₂ => by
    simp [toList, toArray]

/-- Along a block of axes followed by axes of length `1` only, the fiber of an output entry is the
contiguous range of the entries of `a` from its position times the length of the block. -/
theorem rangeList_eq_toList_fiber_block {γ : Type w} (g : α → γ) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) {p c : Nat} (hb : m = blockMask p c (m.length - p - c))
    (h1 : blockInner a.shape p c = 1) (j : List Nat) (hj : InBounds j (reduceShape m a.shape keepdims))
    (h : flatIndex (reduceShape m a.shape keepdims) j * blockMid a.shape p c +
      blockMid a.shape p c ≤ Storage.size a.buf) :
    Storage.rangeList g a.buf (flatIndex (reduceShape m a.shape keepdims) j * blockMid a.shape p c)
        (blockMid a.shape p c) h =
      (a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept hj)).toList.map g := by
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj
  rw [h1, Nat.div_one] at hdiv
  rw [h1, Nat.mod_one] at hmod
  apply List.ext_getElem (by simp [toList, size_toArray_fiber_block hm hb])
  intro r hr₁ hr₂
  simp only [Storage.getElem_rangeList, List.getElem_map, toList, Array.getElem_toList]
  rw [getElem_toArray_fiber_block a m hm hb]
  simp only [toArray, h1, Nat.mul_one, ← hdiv, ← hmod, Nat.add_zero]

@[simp] theorem shape_reduceRunsBlock (f : α → β)
    (B : Option Nat) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1) :
    (a.reduceRunsBlock f B m hm keepdims p c hb h1).shape = reduceShape m a.shape keepdims := by
  rfl

theorem getElem_reduceRunsBlock (f : α → β) {B : Option Nat}
    (hB : B ≠ some 0) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (h1 : blockInner a.shape p c = 1)
    (j : List Nat) (hj : InBounds j (a.reduceRunsBlock f B m hm keepdims p c hb h1).shape) :
    (a.reduceRunsBlock f B m hm keepdims p c hb h1)[j] =
      sumRuns (runLength m a.shape) (B.getD (runLength m a.shape))
        ((a.fiber m hm (reduceKept m keepdims j)
          (inBounds_reduceKept (by simpa using hj))).toList.map f) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hrun := runLength_blockMask (s := a.shape) (show p + c + (m.length - p - c) =
    a.shape.length by lia)
  rw [← hb, h1] at hrun
  simp only [↓reduceIte] at hrun
  rw [getElem_eq_toArray]
  simp only [reduceRunsBlock, toArray, Storage.toArray_ofFn, Array.getElem_ofFn]
  rw [Storage.sumRunsRange_eq _ _ (fun hL => by
    cases B with
    | none => simp; lia
    | some b => cases b with
      | zero => exact absurd rfl hB
      | succ b => simp)]
  simp only [hrun]
  rw [rangeList_eq_toList_fiber_block f a m hm keepdims hb h1 j (by simpa using hj)]

/-- `reduceFoldFirstUntilImpl` folds each fiber from its first entry, as `reduceFoldFirst`, when
`f acc x = acc` for the entries `x` with `skip acc x`, and for every entry once `stop acc`. -/
theorem reduceFoldFirstUntilImpl_eq (f : α → α → α) (skip : α → α → Bool) (stop : α → Bool)
    (hskip : ∀ acc x, skip acc x = true → f acc x = acc)
    (hstop : ∀ acc x, stop acc = true → f acc x = acc) (init : α) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceFoldFirstUntilImpl f skip stop init m hm keepdims =
      a.reduce (·.foldFirst f init) m hm keepdims := by
  unfold reduceFoldFirstUntilImpl
  split
  · rename_i h
    rw [reduce_eq_reduceImpl]
    unfold reduceImpl
    simp only [h, ↓reduceIte]
    congr 1
    rw [Storage.foldFirstUntilRange_eq f skip stop hskip hstop, foldFirst_eq_foldFirstList]
    congr 1
    apply List.ext_getElem (by simp [toList, toArray, Storage.size_eq])
    intro i h₁ h₂
    simp [toList, toArray]
  · dsimp only
    split
    · rename_i hb
      split
      · rename_i h1
        apply NDArray.ext (by simp [reduce])
        intro j hj₁ hj₂
        have hj : InBounds j (reduceShape m a.shape keepdims) := hj₁
        have hlt := flatIndex_lt_block hm hb hj
        rw [h1.1, Nat.mul_one] at hlt
        have hle := Nat.mul_add_le_mul_of_lt (n := blockMid a.shape (maskBlock m).1 (maskBlock m).2)
          hlt
        rw [getElem_reduce, getElem_eq_toArray]
        simp only [toArray, Storage.toArray_ofFn, Array.getElem_ofFn]
        rw [Storage.foldFirstUntilRange_eq f skip stop hskip hstop, foldFirst_eq_foldFirstList,
          ← List.map_id (a.fiber _ _ _ _).toList,
          ← rangeList_eq_toList_fiber_block id a m hm keepdims hb h1.1 j hj (by
            rw [a.size_buf, size_eq_block a.shape _ _, h1.1, Nat.mul_one]
            exact hle)]
        congr 1
        apply List.ext_getElem (by simp)
        intro i h₁ h₂
        simp
      · exact reduceFoldFirstImpl_eq f init a m hm keepdims
    · exact reduceFoldFirstImpl_eq f init a m hm keepdims

/-- `reduceRuns` sums each fiber in NumPy's order. -/
theorem reduceRuns_eq (f : α → β) {B : Option Nat} (hB : B ≠ some 0) (a : NDArray α)
    (m : List Bool) (hm : m.length = a.ndim) (keepdims : Bool) :
    a.reduceRuns f B m hm keepdims = a.reduce (fun x =>
      sumRuns (runLength m a.shape) (B.getD (runLength m a.shape)) (x.toList.map f)) m hm
      keepdims := by
  have hpos : ∀ L, 1 < L → 0 < B.getD L := by
    intro L hL
    cases B with
    | none => simp; lia
    | some b => cases b with
      | zero => exact absurd rfl hB
      | succ b => simp
  have hm' : m.length = a.shape.length := hm
  unfold reduceRuns
  dsimp only
  split
  · rename_i hb
    have hl := le_length_of_eq_blockMask hb
    have hrun := runLength_blockMask (s := a.shape) (show (maskBlock m).1 + (maskBlock m).2 +
      (m.length - (maskBlock m).1 - (maskBlock m).2) = a.shape.length by lia)
    rw [← hb] at hrun
    split
    · rename_i h1
      apply NDArray.ext (by simp [reduceRunsBlock])
      intro j hj₁ hj₂
      rw [getElem_reduce, getElem_reduceRunsBlock f hB]
    · rename_i h1
      simp only [h1, ↓reduceIte] at hrun
      apply NDArray.ext (by simp)
      intro j hj₁ hj₂
      rw [getElem_reduceBlockWith, getElem_reduce]
      simp only [hrun, sumRuns, Nat.le_refl, ↓reduceIte, List.foldl_map, toList, Array.foldl_toList]
      rw [Array.foldl_eq_fold_of_size_eq _ _ (size_toArray_fiber_block hm hb _)]
      simp only [Storage.toArray_ofFn, Array.getElem_ofFn, Nat.zero_add]
  · rename_i hb
    apply NDArray.ext (by simp)
    intro j hj₁ hj₂
    rw [getElem_reduce, getElem_ofFn, Storage.sumRunsRange_eq _ _ (hpos _),
      toList_map_eq_rangeList]

end Sums

/-! ### Sums and products in another type -/

section Map

variable {γ : Type w} [Storage γ]

/-- The fibers of `a.map f` are the fibers of `a`, mapped by `f`. -/
theorem fiber_map (f : α → β) (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) :
    (a.map f).fiber m hm j hj = (a.fiber m hm j hj).map f := by
  have hm' : m.length = (a.map f).ndim := hm
  have hj' : InBounds j (keptShape m (a.map f).shape) := hj
  show (a.map f).fiber m hm' j hj' = _
  apply NDArray.ext (by simp)
  intro k h1 h2
  simp only [getElem_fiber, getElem_map]
  exact congrArg f (getElem_fiber a m hm j hj k (by simpa using h2)).symm

/-- A reduction of `a.map f` is a reduction of `a`, whose fibers are mapped by `f`. -/
theorem reduce_map (φ : NDArray β → γ) (f : α → β) (a : NDArray α) (m : List Bool)
    (hm : m.length = a.ndim) (keepdims : Bool) :
    (a.map f).reduce φ m hm keepdims = a.reduce (fun x => φ (x.map f)) m hm keepdims := by
  unfold reduce
  congr 1
  funext j hj
  exact congrArg φ (fiber_map f a m hm _ _)

theorem reduceAxes_map (φ : NDArray β → γ) (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.map f).reduceAxes φ axis keepdims = a.reduceAxes (fun x => φ (x.map f)) axis keepdims := by
  unfold reduceAxes
  split
  · rename_i m h
    split
    · rename_i m' h'
      have : m = m' := Option.some.inj (h.symm.trans h')
      subst this
      exact reduce_map φ f a m _ keepdims
    · rename_i h'
      exact absurd (h.symm.trans h') (by simp)
  · rename_i h
    split
    · rename_i m' h'
      exact absurd (h.symm.trans h') (by simp)
    · rfl

theorem foldl_map {δ : Type w} (op : δ → β → δ) (init : δ) (f : α → β) (a : NDArray α) :
    (a.map f).foldl op init = a.foldl (fun acc x => op acc (f x)) init := by
  rw [foldl_eq, foldl_eq, toArray_map, Array.foldl_map]

/-- `reduceAxesFoldMap?` succeeds when the axes are valid, with the reduction of `a.map f`. -/
theorem reduceAxesFoldMap?_eq (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    {axis : Option (List Int)} {m : List Bool} (h : axisMask a.ndim axis = some m)
    (keepdims : Bool) :
    a.reduceAxesFoldMap? op init f axis keepdims =
      some ((a.map f).reduceAxes (·.foldl op init) axis keepdims) := by
  unfold reduceAxesFoldMap?
  split
  · rename_i m' h'
    rw [reduceFold_eq, reduceAxes_map, reduceAxes_eq _ a h']
    simp only [foldl_map]
  · rename_i h'
    exact absurd (h.symm.trans h') (by simp)

/-- `reduceAxesFoldMap?` of the entries converted by `f` is `reduceAxesFoldMap?` of `a.map f`,
converted by `id`. -/
theorem reduceAxesFoldMap?_eq_map (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.reduceAxesFoldMap? op init f axis keepdims =
      (a.map f).reduceAxesFoldMap? op init id axis keepdims := by
  cases h : axisMask a.ndim axis with
  | none =>
    have h' : axisMask (a.map f).ndim axis = none := h
    unfold reduceAxesFoldMap?
    split
    · rename_i m hm
      rw [h] at hm
      cases hm
    · split
      · rename_i m hm
        rw [h'] at hm
        cases hm
      · rfl
  | some m =>
    have h' : axisMask (a.map f).ndim axis = some m := h
    rw [reduceAxesFoldMap?_eq op init f a h, reduceAxesFoldMap?_eq op init id (a.map f) h',
      map_eq_self (f := id) (fun _ => rfl)]

/-- `reduceAxesFoldMap?` succeeds exactly when the axes are valid. -/
theorem isSome_reduceAxesFoldMap? (op : β → β → β) (init : β) (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    (a.reduceAxesFoldMap? op init f axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold reduceAxesFoldMap?
  split <;> simp_all

theorem prodMap_eq_reduceAxes [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.prodMap f axis keepdims = a.reduceAxes (·.foldl (fun acc x => acc * f x) 1) axis keepdims :=
  reduceAxesFold_eq ..

/-- `prodMap f` is the product of the entries converted by `f`. -/
theorem prodMap_eq_prod_map [Mul β] [One β] (f : α → β) (a : NDArray α)
    (axis : Option (List Int)) (keepdims : Bool) :
    a.prodMap f axis keepdims = (a.map f).prod axis keepdims := by
  rw [prodMap_eq_reduceAxes, prod_eq_reduceAxes, reduceAxes_map]
  simp only [foldl_map]

theorem prodMap?_eq [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    a.prodMap? f axis keepdims = some (a.prodMap f axis keepdims) := by
  unfold prodMap? prodMap reduceAxesFold reduceAxesFoldMap?
  split
  · rfl
  · rename_i h'
    exact absurd (h.symm.trans h') (by simp)

/-- `prodMap?` succeeds exactly when the axes are valid. -/
theorem isSome_prodMap? [Mul β] [One β] (f : α → β) (a : NDArray α) (axis : Option (List Int))
    (keepdims : Bool) : (a.prodMap? f axis keepdims).isSome = (axisMask a.ndim axis).isSome := by
  unfold prodMap? reduceAxesFoldMap?
  split <;> simp_all

/-- The shape of `prodMap`: that of the reduction along the axes. -/
theorem shape_prodMap [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.prodMap f axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [prodMap_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `prodMap f` at `j`: the product of the entries of the fiber of `j` converted by
`f`, from `1` in row-major order. -/
theorem getElem_prodMap [Mul β] [One β] (f : α → β) (a : NDArray α) {axis : Option (List Int)}
    {m : List Bool} (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.prodMap f axis keepdims).shape) :
    (a.prodMap f axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_prodMap f a h keepdims ▸ hj))).toList.foldl
        (fun acc x => acc * f x) 1 := by
  rw [getElem_of_eq (prodMap_eq_reduceAxes f a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rfl

end Map

/-- `all` reduces each fiber with `&&` from `true`. -/
theorem all_eq_reduceAxes (a : NDArray Bool) (axis : Option (List Int)) (keepdims : Bool) :
    a.all axis keepdims = a.reduceAxes (·.foldl (· && ·) true) axis keepdims :=
  reduceAxesFold_eq ..

/-- `any` reduces each fiber with `||` from `false`. -/
theorem any_eq_reduceAxes (a : NDArray Bool) (axis : Option (List Int)) (keepdims : Bool) :
    a.any axis keepdims = a.reduceAxes (·.foldl (· || ·) false) axis keepdims :=
  reduceAxesFold_eq ..

/-- The shape of `prod`: that of the reduction along the axes. -/
theorem shape_prod [Mul α] [One α] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.prod axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [prod_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `prod` at `j`: the product of the entries of the fiber of `j`, from `1` in
row-major order. -/
theorem getElem_prod [Mul α] [One α] (a : NDArray α) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.prod axis keepdims).shape) :
    (a.prod axis keepdims)[j] =
      (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
        (inBounds_reduceKept (shape_prod a h keepdims ▸ hj))).toList.foldl (· * ·) 1 := by
  rw [getElem_of_eq (prod_eq_reduceAxes a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rfl

/-- The shape of `all`: that of the reduction along the axes. -/
theorem shape_all (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.all axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [all_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `all` at `j` is true exactly when all the entries of the fiber of `j` are true. -/
theorem getElem_all (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.all axis keepdims).shape) :
    (a.all axis keepdims)[j] = (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_all a h keepdims ▸ hj))).toList.all id := by
  rw [getElem_of_eq (all_eq_reduceAxes a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rw [List.foldl_and_eq_and_all, Bool.true_and]
  rfl

/-- The shape of `any`: that of the reduction along the axes. -/
theorem shape_any (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) :
    (a.any axis keepdims).shape = reduceShape m a.shape keepdims := by
  rw [any_eq_reduceAxes, reduceAxes_eq _ a h, shape_reduce]

/-- The entry of `any` at `j` is true exactly when some entry of the fiber of `j` is true. -/
theorem getElem_any (a : NDArray Bool) {axis : Option (List Int)} {m : List Bool}
    (h : axisMask a.ndim axis = some m) (keepdims : Bool) (j : List Nat)
    (hj : InBounds j (a.any axis keepdims).shape) :
    (a.any axis keepdims)[j] = (a.fiber m (length_axisMask h) (reduceKept m keepdims j)
      (inBounds_reduceKept (shape_any a h keepdims ▸ hj))).toList.any id := by
  rw [getElem_of_eq (any_eq_reduceAxes a axis keepdims),
    getElem_of_eq (reduceAxes_eq _ a h keepdims), getElem_reduce, foldl_eq, ← Array.foldl_toList]
  rw [List.foldl_or_eq_or_any, Bool.false_or]
  rfl

end NDArray

end Numeric