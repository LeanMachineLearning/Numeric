/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.Storage
import all Numeric.Storage

/-!
# Properties of `Numeric.Storage`

The theorems about the definitions of `Numeric.Storage`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.Storage`.
-/

public section

universe u v w x

namespace Numeric

namespace Storage

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]

theorem ext_iff {b c : Buf α} : b = c ↔ toArray b = toArray c :=
  ⟨fun h => h ▸ rfl, ext⟩

/-- Pushing `g k` for each `k` of `l`, in order, appends the entries `g k` to the buffer. -/
@[simp] theorem toArray_foldl_push {ι : Type v} (g : ι → α) :
    ∀ (l : List ι) (b : Buf α),
      toArray (l.foldl (fun b k => push b (g k)) b) = toArray b ++ (l.map g).toArray
  | [], b => by simp
  | k :: l, b => by
    rw [List.foldl_cons, toArray_foldl_push g l, toArray_push, List.map_cons, List.toArray_cons,
      Array.push_eq_append, Array.append_assoc]

omit [Storage α] in
/-- Folding `op` over rows, entry by entry, is folding it over the entries in the order of
`q * inner + l`. -/
theorem fold_rows_eq_foldl_ofFn {β : Type v} {δ : Type x} (op : δ → α → δ) (outer inner : Nat)
    (row : (q : Nat) → q < outer → β) (f : β → (l : Nat) → l < inner → α) (init : δ) :
    Nat.fold outer (fun q hq acc => Nat.fold inner (fun l hl acc => op acc (f (row q hq) l hl)) acc)
        init =
      (Array.ofFn (fun k : Fin (outer * inner) =>
        f (row (k / inner) (Nat.div_lt_of_lt_mul' k.isLt)) (k % inner) (Nat.mod_lt_of_lt_mul k.isLt))).foldl
        op init := by
  have h := Nat.fold_fold_op_eq_foldl_fold_fold_push op outer inner row f #[] init
  simp only [Array.foldl_empty] at h
  rw [h]
  have e : Nat.fold outer (fun q hq b => Nat.fold inner (fun l hl b => b.push (f (row q hq) l hl)) b)
      (#[] : Array α) = #[] ++ Array.ofFn (fun k : Fin (outer * inner) =>
        f (row (k / inner) (Nat.div_lt_of_lt_mul' k.isLt)) (k % inner) (Nat.mod_lt_of_lt_mul k.isLt)) :=
    @toArray_fold_rows α (Storage.array α) β outer inner row f #[]
  rw [e, Array.empty_append]

theorem foldFirst_eq (f : α → α → α) (init : α) (b : Buf α) :
    foldFirst f init b = match (toArray b).toList with
      | [] => init
      | x :: xs => xs.foldl f x := by
  unfold foldFirst
  have hs := size_eq b
  by_cases h : 0 < size b
  · simp only [h, ↓reduceDIte, get_eq', ufold_eq_fold]
    have hpos : 0 < (toArray b).size := by lia
    have key := Array.fold_getElem_succ_eq_foldl_tail (toArray b) (size b - 1) (by lia) f
      ((toArray b)[0]'hpos)
    rw [key]
    cases hl : (toArray b).toList with
    | nil => simp [← Array.length_toList, hl] at hpos
    | cons x xs =>
      have : (toArray b)[0]'hpos = x := by
        rw [← Array.getElem_toList]; simp [hl]
      simp [this]
  · simp only [h, ↓reduceDIte]
    have : (toArray b).toList = [] := by
      rw [← Array.length_toList] at hs; exact List.eq_nil_of_length_eq_zero (by lia)
    simp [this]

theorem foldl_eq (f : δ → α → δ) (init : δ) (b : Buf α) :
    foldl f init b = (toArray b).foldl f init := by
  have key : ∀ (n : Nat) (hn : n = (toArray b).size),
      Nat.fold n (fun i h acc => f acc ((toArray b)[i]'(hn ▸ h))) init =
        (toArray b).foldl f init := by
    rintro n rfl
    exact Array.fold_getElem_eq_foldl _ _ _
  simp only [foldl, get_eq', ufold_eq_fold]
  exact key _ (size_eq b)

end Storage

end Numeric
