/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Basic
import all Numeric.NDArray.Basic
public import Numeric.Spec.Shape
public import Numeric.Spec.Storage

/-!
# Properties of `Numeric.NDArray.Basic`

The theorems about the definitions of `Numeric.NDArray.Basic`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Basic`.

## Main theorems

* `ofFn_getElem`, `ofFn_inj`: every array is the `ofFn` of its entries.
* `getElem_full`, `getElem_scalar`, `getElem_zeros`, `getElem_ones`, `getElem_ofArray1`,
  `getElem_eye`.
* `isSome_ofArray?`, `getElem_of_ofArray?_eq_some`, `toArray_of_ofArray?_eq_some`: `ofArray?`
  succeeds exactly when the sizes match, and keeps the row-major order.
* `item_eq`, `item_eq_getElem_toArray`, `item_scalar`.
* `mapSame_eq_map`, `zipWithSameShapeSame_eq`: the in-place versions compute the same arrays.
-/

public section


universe u v w

namespace Numeric

namespace NDArray

open Shape

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

@[simp] theorem length_toList (a : NDArray α) : a.toList.length = a.shape.size := by
  simp [toList]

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

@[simp] theorem shape_full (s : Shape) (x : α) : (full s x).shape = s := by rfl

@[simp] theorem getElem_full (s : Shape) (x : α) (i : List Nat) (h : InBounds i (full s x).shape) :
    (full s x)[i] = x := by
  rw [getElem_eq_toArray]
  simp [toArray, full]

@[simp] theorem shape_scalar (x : α) : (scalar x).shape = [] := by rfl

@[simp] theorem getElem_scalar (x : α) (i : List Nat) (h : InBounds i (scalar x).shape) :
    (scalar x)[i] = x :=
  getElem_full [] x i h

/-- `ofArray?` builds the array when `xs` has as many entries as the shape. -/
theorem ofArray?_eq {s : Shape} {xs : Array α} (h : xs.size = s.size) :
    ofArray? s xs = some (ofArray s xs h) := by
  simp [ofArray?, h]

/-- `ofArray?` succeeds exactly when `xs` has as many entries as the shape. -/
theorem isSome_ofArray? (s : Shape) (xs : Array α) : (ofArray? s xs).isSome ↔ xs.size = s.size := by
  unfold ofArray?
  split <;> simp_all

/-- The result of a successful `ofArray? s xs` has the shape `s`. -/
theorem shape_of_ofArray?_eq_some {s : Shape} {xs : Array α} {a : NDArray α}
    (h : ofArray? s xs = some a) : a.shape = s := by
  unfold ofArray? at h
  split at h
  · cases h; rfl
  · cases h

/-- The entry at `i` of a successful `ofArray? s xs` is the entry of `xs` at the row-major position
of `i`. -/
theorem getElem_of_ofArray?_eq_some {s : Shape} {xs : Array α} {a : NDArray α}
    (h : ofArray? s xs = some a) (i : List Nat) (hi : InBounds i a.shape) :
    a[i] = xs[flatIndex s i]'(by
      have hs := shape_of_ofArray?_eq_some h
      have := (isSome_ofArray? s xs).1 (by rw [h]; rfl)
      rw [this]; exact flatIndex_lt (hs ▸ hi)) := by
  unfold ofArray? at h
  split at h
  · cases h; exact getElem_ofArray ..
  · cases h

/-- The result of a successful `ofArray? s xs` has the entries of `xs` in row-major order. -/
theorem toArray_of_ofArray?_eq_some {s : Shape} {xs : Array α} {a : NDArray α}
    (h : ofArray? s xs = some a) : a.toArray = xs := by
  unfold ofArray? at h
  split at h
  · cases h; exact toArray_ofArray ..
  · cases h

/-- `item` is the entry at the empty multi-index. -/
theorem item_eq (a : NDArray α) (h : a.shape = []) : a.item h = a[([] : List Nat)]'(by rw [h]; trivial) := by
  rfl

/-- The only entry of a 0-dimensional array is its first entry in row-major order. -/
theorem item_eq_getElem_toArray (a : NDArray α) (h : a.shape = []) :
    a.item h = a.toArray[0]'(by rw [size_toArray, h]; decide) := by
  rw [item_eq, getElem_eq_toArray]
  simp only [flatIndex_nil_right]

/-- The entry of `scalar x` is `x`. -/
@[simp] theorem item_scalar (x : α) : (scalar x).item (shape_scalar x) = x := by
  rw [item_eq, getElem_scalar]

/-- `zeros s` has the shape `s`. -/
@[simp] theorem shape_zeros [Zero α] (s : Shape) : (zeros s : NDArray α).shape = s := by rfl

/-- The entries of `zeros s` are `0`. -/
@[simp] theorem getElem_zeros [Zero α] (s : Shape) (i : List Nat)
    (h : InBounds i (zeros s : NDArray α).shape) : (zeros s : NDArray α)[i] = 0 :=
  getElem_full s 0 i h

/-- `ones s` has the shape `s`. -/
@[simp] theorem shape_ones [One α] (s : Shape) : (ones s : NDArray α).shape = s := by rfl

/-- The entries of `ones s` are `1`. -/
@[simp] theorem getElem_ones [One α] (s : Shape) (i : List Nat)
    (h : InBounds i (ones s : NDArray α).shape) : (ones s : NDArray α)[i] = 1 :=
  getElem_full s 1 i h

/-- `ofArray1 xs` has one axis, of length the size of `xs`. -/
@[simp] theorem shape_ofArray1 (xs : Array α) : (ofArray1 xs).shape = [xs.size] := by rfl

/-- The coordinate of a valid multi-index of a 1-dimensional shape is below its length. -/
theorem headD_lt_of_inBounds_singleton {j : List Nat} {n : Nat} (h : InBounds j [n]) :
    j.headD 0 < n := by
  match j, h with
  | [i], h => exact h.1

/-- The entry of `ofArray1 xs` at position `i` is `xs[i]`. -/
@[simp] theorem getElem_ofArray1 (xs : Array α) (j : List Nat) (hj : InBounds j (ofArray1 xs).shape) :
    (ofArray1 xs)[j] = xs[j.headD 0]'(headD_lt_of_inBounds_singleton (by simpa using hj)) := by
  refine (getElem_ofArray [xs.size] xs (by simp) j hj).trans ?_
  match j, hj with
  | [i], _ => simp

/-- `eye n m k` is an `n × m` matrix. -/
@[simp] theorem shape_eye [Zero α] [One α] (n m : Nat) (k : Int) :
    (eye n m k : NDArray α).shape = [n, m] := by rfl

/-- The entry of `eye n m k` at `[i, l]` is `1` when `l = i + k`, and `0` otherwise. -/
@[simp] theorem getElem_eye [Zero α] [One α] (n m : Nat) (k : Int) (j : List Nat)
    (hj : InBounds j (eye n m k : NDArray α).shape) :
    (eye n m k : NDArray α)[j] = if ((j.getD 1 0 : Nat) : Int) = (j.getD 0 0 : Nat) + k then 1 else 0 := by
  simp only [eye, getElem_ofFn, List.getD_eq_getElem?_getD]

theorem foldl_eq {δ : Type v} (f : δ → α → δ) (init : δ) (a : NDArray α) :
    a.foldl f init = a.toArray.foldl f init :=
  Storage.foldl_eq f init a.buf

theorem foldFirst_eq (f : α → α → α) (init : α) (a : NDArray α) :
    a.foldFirst f init = match a.toList with
      | [] => init
      | x :: xs => xs.foldl f x :=
  Storage.foldFirst_eq f init a.buf

@[simp] theorem shape_mapSame (f : α → α) (a : NDArray α) : (mapSame f a).shape = a.shape := by
  rfl

theorem mapSame_eq_map (f : α → α) (a : NDArray α) : mapSame f a = map f a := by
  apply ext (by rfl)
  intro i ha hb
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp [toArray, mapSame, map]

@[simp] theorem getElem_mapSame (f : α → α) (a : NDArray α) (i : List Nat)
    (h : InBounds i (mapSame f a).shape) : (mapSame f a)[i] = f (a[i]'h) := by
  rw [getElem_of_eq (mapSame_eq_map f a), getElem_map]
  rfl

@[simp] theorem shape_zipWithSameShapeSame (f : α → β → α) (a : NDArray α)
    (b : NDArray β) (h : a.shape = b.shape) : (zipWithSameShapeSame f a b h).shape = a.shape := by
  rfl

theorem zipWithSameShapeSame_eq (f : α → β → α) (a : NDArray α)
    (b : NDArray β) (h : a.shape = b.shape) :
    zipWithSameShapeSame f a b h = zipWithSameShape f a b h := by
  apply ext (by rfl)
  intro i ha hb
  rw [getElem_eq_toArray, getElem_eq_toArray]
  simp [toArray, zipWithSameShapeSame, zipWithSameShape]

@[simp] theorem getElem_zipWithSameShapeSame (f : α → β → α)
    (a : NDArray α) (b : NDArray β) (h : a.shape = b.shape) (i : List Nat)
    (hi : InBounds i (zipWithSameShapeSame f a b h).shape) :
    (zipWithSameShapeSame f a b h)[i] = f (a[i]'hi) (b[i]'(h ▸ hi)) := by
  rw [getElem_of_eq (zipWithSameShapeSame_eq f a b h), getElem_zipWithSameShape]
  rfl

end NDArray

end Numeric
