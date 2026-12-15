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
  simp [full]

@[simp] theorem shape_scalar (x : α) : (scalar x).shape = [] := by rfl

@[simp] theorem getElem_scalar (x : α) (i : List Nat) (h : InBounds i (scalar x).shape) :
    (scalar x)[i] = x :=
  getElem_full [] x i h

theorem foldl_eq {δ : Type v} (f : δ → α → δ) (init : δ) (a : NDArray α) :
    a.foldl f init = a.toArray.foldl f init :=
  Storage.foldl_eq f init a.buf

theorem foldFirst_eq (f : α → α → α) (init : α) (a : NDArray α) :
    a.foldFirst f init = match a.toList with
      | [] => init
      | x :: xs => xs.foldl f x :=
  Storage.foldFirst_eq f init a.buf

end NDArray

end Numeric
