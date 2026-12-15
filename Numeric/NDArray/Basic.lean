/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Shape
public import Numeric.Storage

/-!
# N-dimensional arrays

`NDArray α` is the type of n-dimensional arrays with entries of type `α`. An array has a shape,
known when the program runs, and stores its entries in row-major (C) order in a buffer chosen by
`Storage α`. The layout is canonical: two arrays are equal exactly when they have the same shape and
the same entries (`NDArray.ext`).

The entry of `a` at a valid multi-index `i` is `a[i]`. Every operation of the library is specified by
its shape and by a theorem giving `(op a)[i]` in terms of the entries of its arguments. Most operations
are built with `NDArray.ofFn`, whose specification is `getElem_ofFn`.
-/

@[expose] public section

universe u v w

namespace Numeric

/-- An n-dimensional array with entries of type `α`: a shape and the entries in row-major order. -/
structure NDArray (α : Type u) [Storage α] where
  /-- The shape of the array: the length of each axis. -/
  shape : Shape
  /-- The entries, in row-major order. -/
  buf : Storage.Buf α
  size_buf : Storage.size buf = shape.size

namespace NDArray

open Shape

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- The number of axes. -/
def ndim (a : NDArray α) : Nat := a.shape.length

/-- The number of entries. -/
def size (a : NDArray α) : Nat := a.shape.size

/-- The entries, in row-major order. -/
def toArray (a : NDArray α) : Array α := Storage.toArray a.buf

/-- The entries, in row-major order. -/
def toList (a : NDArray α) : List α := a.toArray.toList

@[simp] theorem size_eq_shape_size (a : NDArray α) : a.size = a.shape.size := rfl

@[simp] theorem size_toArray (a : NDArray α) : a.toArray.size = a.shape.size := by
  rw [toArray, ← Storage.size_eq, a.size_buf]

@[simp] theorem length_toList (a : NDArray α) : a.toList.length = a.shape.size := by
  simp [toList]

/-- The entry at the valid multi-index `i`. -/
def get (a : NDArray α) (i : List Nat) (h : InBounds i a.shape) : α :=
  Storage.get a.buf (flatIndex a.shape i) (a.size_buf ▸ flatIndex_lt h)

instance : GetElem (NDArray α) (List Nat) α (fun a i => InBounds i a.shape) where
  getElem a i h := a.get i h

instance : GetElem? (NDArray α) (List Nat) α (fun a i => InBounds i a.shape) where
  getElem? a i := if h : InBounds i a.shape then some a[i] else none

instance : LawfulGetElem (NDArray α) (List Nat) α (fun a i => InBounds i a.shape) where
  getElem?_def a i _ := by
    simp only [getElem?]
    split <;> rfl

theorem flatIndex_lt_size_toArray {a : NDArray α} {i : List Nat} (h : InBounds i a.shape) :
    flatIndex a.shape i < a.toArray.size := by
  simpa using flatIndex_lt h

/-- The entry at `i` is the entry at position `flatIndex a.shape i` of the row-major list of
entries. -/
theorem getElem_eq_toArray (a : NDArray α) (i : List Nat) (h : InBounds i a.shape) :
    a[i] = a.toArray[flatIndex a.shape i]'(flatIndex_lt_size_toArray h) :=
  Storage.get_eq _ _ _

theorem getElem_congr {a : NDArray α} {i j : List Nat} (hij : i = j) (hi : InBounds i a.shape) :
    a[i] = a[j]'(hij ▸ hi) := by
  subst hij; rfl

/-- The entry at position `k` of the row-major list of entries is the entry at
`unflattenIndex a.shape k`. -/
theorem getElem_toArray (a : NDArray α) (k : Nat) (hk : k < a.toArray.size) :
    a.toArray[k] = a[unflattenIndex a.shape k]'(inBounds_unflattenIndex (by simpa using hk)) := by
  rw [getElem_eq_toArray]
  simp only [flatIndex_unflattenIndex (s := a.shape) (by simpa using hk)]

/-- Two arrays are equal when they have the same shape and the same entries. -/
@[ext] theorem ext {a b : NDArray α} (hs : a.shape = b.shape)
    (h : ∀ (i : List Nat) (ha : InBounds i a.shape) (hb : InBounds i b.shape), a[i] = b[i]) :
    a = b := by
  have hbuf : a.toArray = b.toArray := by
    apply Array.ext (by simp [hs])
    intro k hka hkb
    have hk : k < a.shape.size := by simpa using hka
    have hia := inBounds_unflattenIndex hk
    have hib : InBounds (unflattenIndex a.shape k) b.shape := hs ▸ hia
    rw [getElem_toArray, getElem_toArray, h _ hia hib]
    exact getElem_congr (by rw [hs]) hib
  rcases a with ⟨s, ba, ha⟩
  rcases b with ⟨t, bb, hb⟩
  simp only at hs
  subst hs
  simp only [mk.injEq, true_and]
  exact Storage.ext hbuf

theorem ext_iff' {a b : NDArray α} : a = b ↔ a.shape = b.shape ∧ a.toArray = b.toArray := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hs, ht⟩
    apply ext hs
    intro i ha hb
    rw [getElem_eq_toArray, getElem_eq_toArray]
    simp only [ht, hs]

instance [DecidableEq α] : DecidableEq (NDArray α) := fun _ _ =>
  decidable_of_iff _ ext_iff'.symm

/-- Equality of shapes and of entries, compared with `==`. For floats, an array containing a NaN is
not `==` to itself, as in NumPy's `array_equal`. -/
instance [BEq α] : BEq (NDArray α) where
  beq a b := a.shape == b.shape && a.toArray == b.toArray

/-! ### Building arrays -/

/-- The array of shape `s` whose entry at the valid multi-index `i` is `f i h`. -/
@[inline] def ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) : NDArray α where
  shape := s
  buf := Storage.ofFn s.size fun k => f (unflattenIndex s k) (inBounds_unflattenIndex k.2)
  size_buf := by simp

@[simp] theorem shape_ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) :
    (ofFn s f).shape = s := rfl

omit [Storage α] in
theorem apply_congr {s : Shape} (f : (i : List Nat) → InBounds i s → α) {i j : List Nat}
    (hij : i = j) (hi : InBounds i s) : f i hi = f j (hij ▸ hi) := by
  subst hij; rfl

@[simp] theorem getElem_ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) (i : List Nat)
    (h : InBounds i (ofFn s f).shape) : (ofFn s f)[i] = f i h := by
  simp only [getElem_eq_toArray, toArray, ofFn, Storage.toArray_ofFn, Array.getElem_ofFn]
  exact apply_congr f (unflattenIndex_flatIndex h) _

/-- Every array is the `ofFn` of its entries. -/
theorem getElem_of_eq {a b : NDArray α} (hab : a = b) (i : List Nat) (h : InBounds i a.shape) :
    a[i] = b[i]'(hab ▸ h) := by
  subst hab; rfl

theorem ofFn_getElem (a : NDArray α) : ofFn a.shape (fun i h => a[i]) = a := by
  ext i ha hb
  · rfl
  · rw [getElem_ofFn]; rfl

theorem ofFn_inj {s : Shape} {f g : (i : List Nat) → InBounds i s → α} :
    ofFn s f = ofFn s g ↔ ∀ i h, f i h = g i h := by
  constructor
  · intro hfg i h
    rw [← getElem_ofFn s f i h, ← getElem_ofFn s g i h]
    exact getElem_of_eq hfg i h
  · intro hfg
    ext i ha hb
    · rfl
    · rw [getElem_ofFn, getElem_ofFn]; exact hfg i ha

theorem toArray_ofFn (s : Shape) (f : (i : List Nat) → InBounds i s → α) :
    (ofFn s f).toArray = Array.ofFn fun k : Fin s.size => f (unflattenIndex s k) (inBounds_unflattenIndex k.2) := by
  simp [toArray, ofFn]

/-- The array of shape `s` with the entries of `xs`, in row-major order. -/
def ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) : NDArray α :=
  ofFn s fun i hi => xs[flatIndex s i]'(h ▸ flatIndex_lt hi)

/-- The array of shape `s` with the entries of `xs`, in row-major order, if `xs` has the right
number of entries. -/
def ofArray? (s : Shape) (xs : Array α) : Option (NDArray α) :=
  if h : xs.size = s.size then some (ofArray s xs h) else none

@[simp] theorem shape_ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) :
    (ofArray s xs h).shape = s := rfl

@[simp] theorem getElem_ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) (i : List Nat)
    (hi : InBounds i (ofArray s xs h).shape) :
    (ofArray s xs h)[i] = xs[flatIndex s i]'(h ▸ flatIndex_lt hi) := by
  simp [ofArray]

@[simp] theorem toArray_ofArray (s : Shape) (xs : Array α) (h : xs.size = s.size) :
    (ofArray s xs h).toArray = xs := by
  rw [ofArray, toArray_ofFn]
  apply Array.ext (by simp [h])
  intro k hk _
  have hk' : k < s.size := by simpa using hk
  simp only [Array.getElem_ofFn, flatIndex_unflattenIndex hk']

/-- The 1-dimensional array with the entries of `xs`. -/
def ofArray1 (xs : Array α) : NDArray α := ofArray [xs.size] xs (by simp)

/-- The 1-dimensional array with the entries of `xs`. -/
def ofList1 (xs : List α) : NDArray α := ofArray1 xs.toArray

/-- The array of shape `s` all of whose entries are `x`. -/
def full (s : Shape) (x : α) : NDArray α := ofFn s fun _ _ => x

@[simp] theorem shape_full (s : Shape) (x : α) : (full s x).shape = s := rfl

@[simp] theorem getElem_full (s : Shape) (x : α) (i : List Nat) (h : InBounds i (full s x).shape) :
    (full s x)[i] = x := by
  simp [full]

/-- The array of shape `s` all of whose entries are `0`. -/
def zeros [Zero α] (s : Shape) : NDArray α := full s 0

/-- The array of shape `s` all of whose entries are `1`. -/
def ones [One α] (s : Shape) : NDArray α := full s 1

/-- The 0-dimensional array with entry `x`. -/
def scalar (x : α) : NDArray α := full [] x

instance : Inhabited (NDArray α) := ⟨ofArray [0] #[] rfl⟩

@[simp] theorem shape_scalar (x : α) : (scalar x).shape = [] := rfl

@[simp] theorem getElem_scalar (x : α) (i : List Nat) (h : InBounds i (scalar x).shape) :
    (scalar x)[i] = x :=
  getElem_full [] x i h

/-- The only entry of a 0-dimensional array. -/
def item (a : NDArray α) (h : a.shape = []) : α := a.get [] (by rw [h]; trivial)

/-- The `n × m` array with ones on the `k`-th diagonal and zeros elsewhere: the entry at `[i, j]`
is `1` when `j = i + k`. -/
def eye [Zero α] [One α] (n : Nat) (m : Nat := n) (k : Int := 0) : NDArray α :=
  ofFn [n, m] fun i _ => if ((i[1]?.getD 0 : Nat) : Int) = ((i[0]?.getD 0 : Nat) : Int) + k then 1 else 0

/-! ### Entrywise operations on one shape -/

/-- Applies `f` to every entry. -/
@[inline] def map (f : α → β) (a : NDArray α) : NDArray β where
  shape := a.shape
  buf := Storage.map f a.buf
  size_buf := by simp [a.size_buf]

@[simp] theorem shape_map (f : α → β) (a : NDArray α) : (map f a).shape = a.shape := rfl

@[simp] theorem toArray_map (f : α → β) (a : NDArray α) : (map f a).toArray = a.toArray.map f := by
  simp [map, toArray]

@[simp] theorem getElem_map (f : α → β) (a : NDArray α) (i : List Nat)
    (h : InBounds i (map f a).shape) : (map f a)[i] = f (a[i]'h) := by
  show Storage.get _ _ _ = f (Storage.get _ _ _)
  simp [map]

/-- Combines two arrays of the same shape entry by entry. -/
@[inline] def zipWithSameShape (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : NDArray γ where
  shape := a.shape
  buf := Storage.zipWith f a.buf b.buf (by rw [a.size_buf, b.size_buf, h])
  size_buf := by simp [a.size_buf]

@[simp] theorem shape_zipWithSameShape (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) : (zipWithSameShape f a b h).shape = a.shape := rfl

@[simp] theorem getElem_zipWithSameShape (f : α → β → γ) (a : NDArray α) (b : NDArray β)
    (h : a.shape = b.shape) (i : List Nat) (hi : InBounds i (zipWithSameShape f a b h).shape) :
    (zipWithSameShape f a b h)[i] = f (a[i]'hi) (b[i]'(h ▸ hi)) := by
  show Storage.get _ _ _ = f (Storage.get _ _ _) (Storage.get _ _ _)
  simp [zipWithSameShape, h]

/-- Folds `f` over the entries in row-major order. -/
@[inline] def foldl {δ : Type v} (f : δ → α → δ) (init : δ) (a : NDArray α) : δ :=
  Storage.foldl f init a.buf

theorem foldl_eq {δ : Type v} (f : δ → α → δ) (init : δ) (a : NDArray α) :
    a.foldl f init = a.toArray.foldl f init :=
  Storage.foldl_eq f init a.buf

/-- Folds `f` over the entries after the first one, in row-major order, starting from the first one;
returns `init` if there is no entry. This is the order of NumPy's reductions without an initial
value. -/
@[inline] def foldFirst (f : α → α → α) (init : α) (a : NDArray α) : α :=
  Storage.foldFirst f init a.buf

theorem foldFirst_eq (f : α → α → α) (init : α) (a : NDArray α) :
    a.foldFirst f init = match a.toList with
      | [] => init
      | x :: xs => xs.foldl f x :=
  Storage.foldFirst_eq f init a.buf

end NDArray

end Numeric
