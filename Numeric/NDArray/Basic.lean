/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic.Defs
public import Numeric.NDArray.Basic.Impl

/-!
# N-dimensional arrays

`NDArray α` is the type of n-dimensional arrays with entries of type `α`. An array has a shape,
known when the program runs, and stores its entries in row-major (C) order in a buffer chosen by
`Storage α`. The layout is canonical: two arrays are equal exactly when they have the same shape and
the same entries (`NDArray.ext`).

The entry of `a` at a valid multi-index `i` is `a[i]`. Every operation of the library is specified by
its shape and by a theorem giving `(op a)[i]` in terms of the entries of its arguments. Most operations
are built with `NDArray.ofFn`, whose specification is `getElem_ofFn`.

The structure and its accessors are in `Numeric.NDArray.Basic.Defs`, and the code of the
specifications of this file, their `*Impl` twins, in `Numeric.NDArray.Basic.Impl`. This module
imports both, so that importing it gives the whole of the arrays' basic API.
-/

@[expose] public section

universe u v w

namespace Numeric

namespace NDArray

open Shape

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-! ### Building arrays

`ofFn` is the specification of every array built entry by entry: it pushes the entries in
row-major order by a fold over `List.finRange`, a structural recursion that the kernel and
`decide` evaluate. Its code is `ofFnImpl` (`ofFn_eq_ofFnImpl`), the loop of `Storage.ofFn` with a
machine-integer counter. `ofArray`, `full`, `eye`, `map`, `mapSame`, `zipWithSameShape` and
`zipWithSameShapeSame` are specified through `ofFn`, each with its code in a `*Impl` twin. The twins
are in `Numeric.NDArray.Basic.Impl`. -/

/-- The array of shape `s` whose entry at the valid multi-index `i` is `f i h`. This is the
specification; the code is `ofFnImpl` (`ofFn_eq_ofFnImpl`). -/
noncomputable def ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) : NDArray α where
  shape := s
  buf := (List.finRange s.size).foldl
    (fun b (k : Fin s.size) => Storage.push b (f (unflattenIndex s k) (inBounds_unflattenIndex k.2)))
    (Storage.empty s.size)
  size_buf := by simp [Storage.size_eq]

@[simp] theorem shape_ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) :
    (ofFn s f).shape = s := rfl

theorem toArray_ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) :
    (ofFn s f).toArray = Array.ofFn fun k : Fin s.size => f (unflattenIndex s k) (inBounds_unflattenIndex k.2) := by
  apply Array.ext (by simp [toArray, ofFn])
  intro k _ _
  simp [toArray, ofFn]

theorem toArray_ofFnImpl (s : Shape) (f : (i : List Nat) → InBounds i s → α) :
    (ofFnImpl s f).toArray = Array.ofFn fun k : Fin s.size => f (unflattenIndex s k) (inBounds_unflattenIndex k.2) := by
  simp [toArray, ofFnImpl]

/-- The code of `ofFn` computes `ofFn`. -/
@[csimp] theorem ofFn_eq_ofFnImpl : @ofFn = @ofFnImpl := by
  funext α _ s f
  exact ext_iff'.2 ⟨rfl, by rw [toArray_ofFn, toArray_ofFnImpl]⟩

omit [Storage α] in
theorem apply_congr {s : Shape} (f : (i : List Nat) → InBounds i s → α) {i j : List Nat}
    (hij : i = j) (hi : InBounds i s) : f i hi = f j (hij ▸ hi) := by
  subst hij; rfl

@[simp] theorem getElem_ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) (i : List Nat)
    (h : InBounds i (ofFn s f).shape) : (ofFn s f)[i] = f i h := by
  simp only [getElem_eq_toArray, toArray_ofFn, Array.getElem_ofFn]
  exact apply_congr f (unflattenIndex_flatIndex h) _

/-- The array of shape `s` with the entries of `xs`, in row-major order: the entry at `i` is the
entry of `xs` at `flatIndex s i`. This is the specification; the code is `ofArrayImpl`
(`ofArray_eq_ofArrayImpl`). -/
noncomputable def ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) : NDArray α :=
  ofFn s fun i hi => xs[flatIndex s i]'(h ▸ flatIndex_lt hi)

@[simp] theorem toArray_ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) :
    (ofArray s xs h).toArray = xs := by
  apply Array.ext (by simp [ofArray, toArray_ofFn, h])
  intro k hk _
  simp only [ofArray, toArray_ofFn, Array.getElem_ofFn]
  exact getElem_congr_idx (flatIndex_unflattenIndex (by simpa [ofArray] using hk))

/-- The code of `ofArray` computes `ofArray`. -/
@[csimp] theorem ofArray_eq_ofArrayImpl : @ofArray = @ofArrayImpl := by
  funext α _ s xs h
  refine ext_iff'.2 ⟨rfl, ?_⟩
  rw [toArray_ofArray]
  apply Array.ext (by simp [toArray, ofArrayImpl])
  intro k _ _
  simp [toArray, ofArrayImpl]

/-- The array of shape `s` with the entries of `xs`, in row-major order, if `xs` has the right
number of entries. -/
def ofArray? (s : Shape) (xs : Array α) : Option (NDArray α) :=
  if h : xs.size = s.size then some (ofArray s xs h) else none

@[simp] theorem shape_ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) :
    (ofArray s xs h).shape = s := rfl

@[simp] theorem getElem_ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) (i : List Nat)
    (hi : InBounds i (ofArray s xs h).shape) :
    (ofArray s xs h)[i] = xs[flatIndex s i]'(h ▸ flatIndex_lt hi) :=
  getElem_ofFn ..

/-- The 1-dimensional array with the entries of `xs`. -/
def ofArray1 (xs : Array α) : NDArray α := ofArray [xs.size] xs (by simp)

/-- The 1-dimensional array with the entries of `xs`. -/
def ofList1 (xs : List α) : NDArray α := ofArray1 xs.toArray

/-- The array of shape `s` all of whose entries are `x`. This is the specification; the code is
`fullImpl` (`full_eq_fullImpl`). -/
noncomputable def full (s : Shape) (x : α) : NDArray α := ofFn s fun _ _ => x

theorem full_eq_ofFn (s : Shape) (x : α) : full s x = ofFn s fun _ _ => x := by
  rfl

/-- The code of `full` computes `full`. -/
@[csimp] theorem full_eq_fullImpl : @full = @fullImpl := by
  funext α _ s x
  refine ext_iff'.2 ⟨rfl, ?_⟩
  rw [full_eq_ofFn, toArray_ofFn]
  apply Array.ext (by simp [toArray, fullImpl])
  intro k _ _
  simp [toArray, fullImpl]

/-- The array of shape `s` all of whose entries are `0`. -/
def zeros [Zero α] (s : Shape) : NDArray α := full s 0

/-- The array of shape `s` all of whose entries are `1`. -/
def ones [One α] (s : Shape) : NDArray α := full s 1

/-- The 0-dimensional array with entry `x`. -/
def scalar (x : α) : NDArray α := full [] x

instance : Inhabited (NDArray α) := ⟨ofArray [0] #[] rfl⟩

/-- The `n × m` array with ones on the `k`-th diagonal and zeros elsewhere: the entry at `[i, j]`
is `1` when `j = i + k`. This is the specification; the code is `eyeImpl` (`eye_eq_eyeImpl`). -/
noncomputable def eye [Zero α] [One α] (n : Nat) (m : Nat := n) (k : Int := 0) : NDArray α :=
  ofFn [n, m] fun i _ => if ((i[1]?.getD 0 : Nat) : Int) = ((i[0]?.getD 0 : Nat) : Int) + k then 1 else 0

/-- The code of `eye` computes `eye`. -/
@[csimp] theorem eye_eq_eyeImpl : @eye = @eyeImpl := by
  funext α _ _ _ n m k
  refine ext_iff'.2 ⟨rfl, ?_⟩
  rw [eye, toArray_ofFn]
  apply Array.ext (by simp [toArray, eyeImpl])
  intro i _ _
  simp [toArray, eyeImpl]

/-! ### Entrywise operations on one shape -/

/-- Applies `f` to every entry. This is the specification; the code is `mapImpl`
(`map_eq_mapImpl`). -/
noncomputable def map (f : α → β) (a : NDArray α) : NDArray β :=
  ofFn a.shape fun i h => f (a[i]'h)

@[simp] theorem shape_map (f : α → β) (a : NDArray α) : (map f a).shape = a.shape := rfl

@[simp] theorem toArray_map (f : α → β) (a : NDArray α) : (map f a).toArray = a.toArray.map f := by
  apply Array.ext (by simp [map, toArray_ofFn])
  intro k _ _
  simp only [map, toArray_ofFn, Array.getElem_ofFn, Array.getElem_map, getElem_toArray]

/-- The code of `map` computes `map`. -/
@[csimp] theorem map_eq_mapImpl : @map = @mapImpl := by
  funext α β _ _ f a
  exact ext_iff'.2 ⟨rfl, by rw [toArray_map]; simp [mapImpl, toArray]⟩

@[simp] theorem getElem_map (f : α → β) (a : NDArray α) (i : List Nat)
    (h : InBounds i (map f a).shape) : (map f a)[i] = f (a[i]'h) :=
  getElem_ofFn ..

/-- Applies `f` to every entry, in place when the buffer of `a` is not shared: the version of `map`
for functions from a type to itself (`mapSame_eq_map`). This is the specification; the code is
`mapSameImpl` (`mapSame_eq_mapSameImpl`). -/
noncomputable def mapSame (f : α → α) (a : NDArray α) : NDArray α := map f a

/-- The code of `mapSame` computes `mapSame`. -/
@[csimp] theorem mapSame_eq_mapSameImpl : @mapSame = @mapSameImpl := by
  funext α _ f a
  exact ext_iff'.2 ⟨rfl, by rw [mapSame, toArray_map]; simp [mapSameImpl, toArray]⟩

/-- Combines two arrays of the same shape entry by entry. This is the specification; the code is
`zipWithSameShapeImpl` (`zipWithSameShape_eq_zipWithSameShapeImpl`). -/
noncomputable def zipWithSameShape (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : NDArray γ :=
  ofFn a.shape fun i hi => f (a[i]'hi) (b[i]'(h ▸ hi))

@[simp] theorem shape_zipWithSameShape (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : (zipWithSameShape f a b h).shape = a.shape := rfl

@[simp] theorem getElem_zipWithSameShape (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) (i : List Nat) (hi : InBounds i (zipWithSameShape f a b h).shape) :
    (zipWithSameShape f a b h)[i] = f (a[i]'hi) (b[i]'(h ▸ hi)) :=
  getElem_ofFn ..

theorem getElem_zipWithSameShapeImpl (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) (i : List Nat) (hi : InBounds i (zipWithSameShapeImpl f a b h).shape) :
    (zipWithSameShapeImpl f a b h)[i] = f (a[i]'hi) (b[i]'(h ▸ hi)) := by
  show Storage.get _ _ _ = f (Storage.get _ _ _) (Storage.get _ _ _)
  simp [zipWithSameShapeImpl, h]

/-- The code of `zipWithSameShape` computes `zipWithSameShape`. -/
@[csimp] theorem zipWithSameShape_eq_zipWithSameShapeImpl :
    @zipWithSameShape = @zipWithSameShapeImpl := by
  funext α β γ _ _ _ f a b h
  apply ext (by rfl)
  intro i hi _
  rw [getElem_zipWithSameShape, getElem_zipWithSameShapeImpl]
  rfl

/-- Combines two arrays of the same shape entry by entry, in place in the buffer of `a` when it is
not shared: the version of `zipWithSameShape` for functions whose result has the type of their first
argument. This is the specification; the code is `zipWithSameShapeSameImpl`
(`zipWithSameShapeSame_eq_zipWithSameShapeSameImpl`). -/
noncomputable def zipWithSameShapeSame (f : α → β → α) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : NDArray α :=
  zipWithSameShape f a b h

/-- The code of `zipWithSameShapeSame` computes `zipWithSameShapeSame`. -/
@[csimp] theorem zipWithSameShapeSame_eq_zipWithSameShapeSameImpl :
    @zipWithSameShapeSame = @zipWithSameShapeSameImpl := by
  funext α β _ _ f a b h
  refine ext_iff'.2 ⟨rfl, ?_⟩
  rw [zipWithSameShapeSame, zipWithSameShape_eq_zipWithSameShapeImpl]
  simp [zipWithSameShapeImpl, zipWithSameShapeSameImpl, toArray]

end NDArray

end Numeric
