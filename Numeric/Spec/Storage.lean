/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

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

omit [Storage α] in
theorem _root_.Nat.fold_op_eq_foldl_fold_push {δ : Type x} (op : δ → α → δ) :
    ∀ (n : Nat) (g : (i : Nat) → i < n → α) (xs : Array α) (x : δ),
    Nat.fold n (fun i h acc => op acc (g i h)) (xs.foldl op x) =
      (Nat.fold n (fun i h b => b.push (g i h)) xs).foldl op x
  | 0, _, _, _ => by simp
  | n + 1, g, xs, x => by
    rw [Nat.fold_succ, Nat.fold_succ, Array.foldl_push,
      Nat.fold_op_eq_foldl_fold_push op n (fun i h => g i (by lia)) xs x]

omit [Storage α] in
theorem _root_.Nat.fold_rows_op_eq_foldl {β : Type v} {δ : Type x} (op : δ → α → δ) :
    ∀ (outer inner : Nat) (row : (q : Nat) → q < outer → β) (f : β → (l : Nat) → l < inner → α)
      (xs : Array α) (x : δ),
    Nat.fold outer (fun q hq acc => Nat.fold inner (fun l hl acc => op acc (f (row q hq) l hl)) acc)
        (xs.foldl op x) =
      (Nat.fold outer (fun q hq b => Nat.fold inner (fun l hl b => b.push (f (row q hq) l hl)) b)
        xs).foldl op x
  | 0, _, _, _, _, _ => by simp
  | outer + 1, inner, row, f, xs, x => by
    rw [Nat.fold_succ, Nat.fold_succ,
      Nat.fold_rows_op_eq_foldl op outer inner (fun q hq => row q (by lia)) f xs x,
      Nat.fold_op_eq_foldl_fold_push]

omit [Storage α] in
/-- Folding `op` over rows, entry by entry, is folding it over the entries in the order of
`q * inner + l`. -/
theorem fold_rows_eq_foldl_ofFn {β : Type v} {δ : Type x} (op : δ → α → δ) (outer inner : Nat)
    (row : (q : Nat) → q < outer → β) (f : β → (l : Nat) → l < inner → α) (init : δ) :
    Nat.fold outer (fun q hq acc => Nat.fold inner (fun l hl acc => op acc (f (row q hq) l hl)) acc)
        init =
      (Array.ofFn (fun k : Fin (outer * inner) =>
        f (row (k / inner) (div_lt_of_lt_mul' k.isLt)) (k % inner) (mod_lt_of_lt_mul' k.isLt))).foldl
        op init := by
  have h := Nat.fold_rows_op_eq_foldl op outer inner row f #[] init
  simp only [Array.foldl_empty] at h
  rw [h]
  have e : Nat.fold outer (fun q hq b => Nat.fold inner (fun l hl b => b.push (f (row q hq) l hl)) b)
      (#[] : Array α) = #[] ++ Array.ofFn (fun k : Fin (outer * inner) =>
        f (row (k / inner) (div_lt_of_lt_mul' k.isLt)) (k % inner) (mod_lt_of_lt_mul' k.isLt)) :=
    @toArray_fold_rows α (Storage.array α) β outer inner row f #[]
  rw [e, Array.empty_append]

omit [Storage α] in
theorem _root_.Array.fold_getElem_eq_foldl (xs : Array α) (f : δ → α → δ) (init : δ) :
    Nat.fold xs.size (fun i h acc => f acc xs[i]) init = xs.foldl f init := by
  rw [Nat.fold_eq_finRange_foldl, ← Array.foldl_toList]
  have h : (List.finRange xs.size).map (fun i => xs[i]) = xs.toList := by
    apply List.ext_getElem <;> simp
  rw [← h, List.foldl_map]
  congr 1

omit [Storage α] in
theorem _root_.Array.fold_getElem_succ_eq_foldl_tail (xs : Array α) (n : Nat) (hn : n + 1 = xs.size)
    (f : α → α → α) (init : α) :
    Nat.fold n (fun i h acc => f acc (xs[i + 1]'(by lia))) init = xs.toList.tail.foldl f init := by
  rw [Nat.fold_eq_finRange_foldl]
  have h : (List.finRange n).map (fun i => xs[i.val + 1]'(by lia)) = xs.toList.tail := by
    apply List.ext_getElem
      (by simp only [List.length_map, List.length_finRange, List.length_tail, Array.length_toList]; lia)
    intro i h₁ h₂
    rw [List.getElem_map, List.getElem_tail]
    simp
  rw [← h, List.foldl_map]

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
