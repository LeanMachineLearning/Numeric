/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Shape
public import Numeric.Properties.Shape
public import Numeric.Storage
public import Numeric.Properties.Storage

/-!
# N-dimensional arrays: the type and its accessors

`NDArray α` is the type of n-dimensional arrays with entries of type `α`. An array has a shape,
known when the program runs, and stores its entries in row-major (C) order in a buffer chosen by
`Storage α`. The layout is canonical: two arrays are equal exactly when they have the same shape and
the same entries (`NDArray.ext`).

This file holds the structure and what reads it: `shape`, `ndim`, `size`, `toArray`, `toList`, the
entry `a[i]` at a valid multi-index `i`, `item`, the folds `foldl` and `foldFirst`, and the
extensionality theorems. It sits below every other module of the library;
`Numeric.NDArray.Basic` adds the ways to build arrays.
-/

@[expose] public section

universe u v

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

variable {α : Type u} [Storage α]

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

/-- The only entry of a 0-dimensional array. -/
def item (a : NDArray α) (h : a.shape = []) : α := a.get [] (by rw [h]; trivial)

/-- Folds `f` over the entries in row-major order. -/
@[inline] def foldl {δ : Type v} (f : δ → α → δ) (init : δ) (a : NDArray α) : δ :=
  Storage.foldl f init a.buf

/-- Folds `f` over the entries after the first one, in row-major order, starting from the first one;
returns `init` if there is no entry. This is the order of NumPy's reductions without an initial
value. -/
@[inline] def foldFirst (f : α → α → α) (init : α) (a : NDArray α) : α :=
  Storage.foldFirst f init a.buf

end NDArray

end Numeric
