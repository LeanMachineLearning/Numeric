/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

import all Init.Data.FloatArray.Basic

/-!
# Storage

`Storage α` chooses the buffer type that holds the entries of arrays of elements of type `α`.
`Float` entries live in an unboxed `FloatArray`. Every other type in this file uses `Array α`, through
`Storage.array`. Each buffer type comes with a model, `toArray`, and its operations are specified
against that model, so that proofs about arrays only ever see `Array α`.

To store a new element type `α` in arrays, declare `instance : Storage α := Storage.array α`.
-/

@[expose] public section

universe u v w x

namespace Numeric

/-- A buffer type for elements of type `α`, specified by its model `toArray : Buf → Array α`. -/
class Storage (α : Type u) where
  /-- The buffer type. -/
  Buf : Type u
  /-- The entries of a buffer, as an array. Buffers are specified against this model. -/
  toArray : Buf → Array α
  /-- Buffers with the same entries are equal. -/
  ext {b c : Buf} : toArray b = toArray c → b = c
  /-- The number of entries of a buffer. -/
  size : Buf → Nat
  size_eq (b : Buf) : size b = (toArray b).size
  /-- The entry at a position. -/
  get (b : Buf) (i : Nat) (h : i < size b) : α
  get_eq (b : Buf) (i : Nat) (h : i < size b) : get b i h = (toArray b)[i]'(size_eq b ▸ h)
  /-- An empty buffer, with room reserved for `capacity` entries. -/
  empty (capacity : Nat) : Buf
  toArray_empty (capacity : Nat) : toArray (empty capacity) = #[]
  /-- Appends an entry. -/
  push (b : Buf) (x : α) : Buf
  toArray_push (b : Buf) (x : α) : toArray (push b x) = (toArray b).push x

namespace Storage

/-- The storage of `α` in `Array α`. -/
@[reducible] def array (α : Type u) : Storage α where
  Buf := Array α
  toArray := id
  ext h := h
  size := Array.size
  size_eq _ := rfl
  get b i h := b[i]
  get_eq _ _ _ := rfl
  empty c := Array.emptyWithCapacity c
  toArray_empty _ := rfl
  push := Array.push
  toArray_push _ _ := rfl

instance : Storage Float where
  Buf := FloatArray
  toArray := FloatArray.data
  ext {b c} h := by cases b; cases c; simp_all
  size := FloatArray.size
  size_eq b := by cases b; rfl
  get b i h := b.get i h
  get_eq b _ _ := by cases b; rfl
  empty c := FloatArray.emptyWithCapacity c
  toArray_empty _ := by simp [FloatArray.emptyWithCapacity]
  push := FloatArray.push
  toArray_push b _ := by cases b; rfl

instance : Storage Float32 := array Float32
instance : Storage Bool := array Bool
instance : Storage Nat := array Nat
instance : Storage Int := array Int
instance : Storage Rat := array Rat
instance : Storage UInt8 := array UInt8
instance : Storage UInt16 := array UInt16
instance : Storage UInt32 := array UInt32
instance : Storage UInt64 := array UInt64
instance : Storage Int8 := array Int8
instance : Storage Int16 := array Int16
instance : Storage Int32 := array Int32
instance : Storage Int64 := array Int64

attribute [simp] toArray_empty toArray_push

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]

theorem ext_iff {b c : Buf α} : b = c ↔ toArray b = toArray c :=
  ⟨fun h => h ▸ rfl, ext⟩

@[simp] theorem get_eq' (b : Buf α) (i : Nat) (h : i < size b) :
    get b i h = (toArray b)[i]'(size_eq b ▸ h) :=
  get_eq b i h

/-- The buffer with entries `f 0, …, f (n - 1)`. -/
@[inline] def ofFn (n : Nat) (f : Fin n → α) : Buf α :=
  Nat.fold n (fun i h b => push b (f ⟨i, h⟩)) (empty n)

theorem toArray_fold_push : ∀ (n : Nat) (f : Fin n → α) (b : Buf α),
    toArray (Nat.fold n (fun i h b => push b (f ⟨i, h⟩)) b) = toArray b ++ Array.ofFn f
  | 0, f, b => by simp
  | n + 1, f, b => by
    have ih := toArray_fold_push n (fun i => f i.castSucc) b
    simp only [Fin.castSucc_mk] at ih
    rw [Nat.fold_succ, toArray_push, ih, Array.ofFn_succ, Array.push_eq_append,
      Array.push_eq_append, Array.append_assoc]

@[simp] theorem toArray_ofFn (n : Nat) (f : Fin n → α) : toArray (ofFn n f) = Array.ofFn f := by
  simp [ofFn, toArray_fold_push]

@[simp] theorem size_ofFn (n : Nat) (f : Fin n → α) : size (ofFn n f) = n := by
  simp [size_eq]

/-- The buffer with entries `f (row q) l` for `q < outer` and `l < inner`, in the order of
`q * inner + l`: `outer` rows of `inner` entries, built row by row. `row q` is computed once per row. -/
@[inline] def ofFn2 {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α) : Buf α :=
  Nat.fold outer (fun q hq b =>
    let r := row q hq
    Nat.fold inner (fun l hl b => push b (f r l hl)) b)
    (empty (outer * inner))

theorem div_lt_of_lt_mul' {k outer inner : Nat} (h : k < outer * inner) : k / inner < outer := by
  have : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact (Nat.div_lt_iff_lt_mul this).2 h

theorem mod_lt_of_lt_mul' {k outer inner : Nat} (h : k < outer * inner) : k % inner < inner := by
  have : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact Nat.mod_lt _ this

theorem toArray_fold_push' (n : Nat) (f : (i : Nat) → i < n → α) (b : Buf α) :
    toArray (Nat.fold n (fun i h b => push b (f i h)) b) =
      toArray b ++ Array.ofFn (fun i : Fin n => f i.val i.isLt) :=
  toArray_fold_push n (fun i => f i.val i.isLt) b

theorem toArray_fold_rows {β : Type v} : ∀ (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α) (b : Buf α),
    toArray (Nat.fold outer (fun q hq b => Nat.fold inner (fun l hl b => push b (f (row q hq) l hl)) b) b) =
      toArray b ++ Array.ofFn (fun k : Fin (outer * inner) =>
        f (row (k / inner) (div_lt_of_lt_mul' k.isLt)) (k % inner) (mod_lt_of_lt_mul' k.isLt))
  | 0, inner, row, f, b => by simp
  | outer + 1, inner, row, f, b => by
    have ih := toArray_fold_rows outer inner (fun q hq => row q (by lia)) f b
    rw [Nat.fold_succ, toArray_fold_push', ih, Array.append_assoc]
    congr 1
    apply Array.ext (by simp [Nat.succ_mul])
    intro k h₁ h₂
    simp only [Array.size_append, Array.size_ofFn] at h₁
    rw [Array.getElem_ofFn]
    by_cases hk : k < outer * inner
    · rw [Array.getElem_append_left (by simpa using hk), Array.getElem_ofFn]
    · rw [Array.getElem_append_right (by simp; lia), Array.getElem_ofFn]
      have hq : k / inner = outer := by
        have hpos : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; simp at h₁)
        apply Nat.le_antisymm
        · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.succ_mul]; lia))
        · exact (Nat.le_div_iff_mul_le hpos).2 (by lia)
      have hl : k % inner = k - outer * inner := by
        have := Nat.div_add_mod' k inner
        rw [hq] at this
        lia
      simp only [Array.size_ofFn]
      congr 1
      · congr 1
        exact hq.symm
      · exact hl.symm

@[simp] theorem toArray_ofFn2 {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α) :
    toArray (ofFn2 outer inner row f) = Array.ofFn (fun k : Fin (outer * inner) =>
      f (row (k / inner) (div_lt_of_lt_mul' k.isLt)) (k % inner) (mod_lt_of_lt_mul' k.isLt)) := by
  simp [ofFn2, toArray_fold_rows]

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

/-- Applies `f` to every entry. -/
@[inline] def map (f : α → β) (b : Buf α) : Buf β :=
  ofFn (size b) fun i => f (get b i i.2)

@[simp] theorem toArray_map (f : α → β) (b : Buf α) : toArray (map f b) = (toArray b).map f := by
  apply Array.ext
  · simp [map, size_eq]
  · intro i h₁ h₂
    simp [map]

@[simp] theorem size_map (f : α → β) (b : Buf α) : size (map f b) = size b := by
  simp [map]

/-- Combines the entries of two buffers of the same size, position by position. -/
@[inline] def zipWith (f : α → β → γ) (b : Buf α) (c : Buf β) (h : size b = size c) : Buf γ :=
  ofFn (size b) fun i => f (get b i i.2) (get c i (h ▸ i.2))

@[simp] theorem toArray_zipWith (f : α → β → γ) (b : Buf α) (c : Buf β) (h : size b = size c) :
    toArray (zipWith f b c h) = Array.zipWith f (toArray b) (toArray c) := by
  have h' : (toArray b).size = (toArray c).size := by rw [← size_eq, ← size_eq, h]
  apply Array.ext
  · simp [zipWith, size_eq, h']
  · intro i h₁ h₂
    simp [zipWith]

@[simp] theorem size_zipWith (f : α → β → γ) (b : Buf α) (c : Buf β) (h : size b = size c) :
    size (zipWith f b c h) = size b := by
  simp [zipWith]

/-- Folds `f` over the entries, from the first to the last. -/
@[inline] def foldl (f : δ → α → δ) (init : δ) (b : Buf α) : δ :=
  Nat.fold (size b) (fun i h acc => f acc (get b i h)) init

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

/-- Folds `f` over the entries after the first one, starting from the first one, or returns `init`
if the buffer is empty. This is the order of NumPy's reductions without an initial value. -/
@[inline] def foldFirst (f : α → α → α) (init : α) (b : Buf α) : α :=
  let n := size b
  if h : 0 < n then
    Nat.fold (n - 1) (fun i hi acc => f acc (get b (i + 1) (by lia))) (get b 0 h)
  else init

theorem foldFirst_eq (f : α → α → α) (init : α) (b : Buf α) :
    foldFirst f init b = match (toArray b).toList with
      | [] => init
      | x :: xs => xs.foldl f x := by
  unfold foldFirst
  have hs := size_eq b
  by_cases h : 0 < size b
  · simp only [h, ↓reduceDIte, get_eq']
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
  simp only [foldl, get_eq']
  exact key _ (size_eq b)

end Storage

end Numeric
