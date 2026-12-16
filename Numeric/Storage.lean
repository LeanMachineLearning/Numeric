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

/-! ### Loops -/

/-- Folds `f` over `i.toNat, …, n - 1`, counting with a `USize`: the loop of `ufold`. -/
@[specialize] def uloop {β : Type v} (n : Nat) (nU : USize) (hnU : nU.toNat = n)
    (f : (i : Nat) → i < n → β → β) (i : USize) (acc : β) : β :=
  if h : i < nU then
    uloop n nU hnU f (i + 1) (f i.toNat (hnU ▸ USize.lt_iff_toNat_lt.1 h) acc)
  else acc
termination_by n - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.1 h
  have := nU.toNat_lt_size
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by lia)]
  lia

/-- Folds `f` over `i.toNat, …, n - 1`, counting with a `UInt32`: the loop of `ufold` when `n` fits.
The index `i.toNat` passed to `f` is then known to be a small natural number, which the C compiler
uses to drop the checks of `Nat` arithmetic. -/
@[specialize] def uloop32 {β : Type v} (n : Nat) (nU : UInt32) (hnU : nU.toNat = n)
    (f : (i : Nat) → i < n → β → β) (i : UInt32) (acc : β) : β :=
  if h : i < nU then
    uloop32 n nU hnU f (i + 1) (f i.toNat (hnU ▸ UInt32.lt_iff_toNat_lt.1 h) acc)
  else acc
termination_by n - i.toNat
decreasing_by
  have := UInt32.lt_iff_toNat_lt.1 h
  have := nU.toNat_lt_size
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by lia)]
  lia

/-- `Nat.fold n f init`, computed with a `UInt32` counter when `n` fits in a `UInt32`, else with a
`USize` counter when it fits in a `USize`: the counter then costs machine arithmetic instead of
`Nat` arithmetic. `ufold_eq_fold` states that the result is `Nat.fold n f init`. -/
@[inline] def ufold {β : Type v} (n : Nat) (f : (i : Nat) → i < n → β → β) (init : β) : β :=
  if hn : n < UInt32.size then uloop32 n n.toUInt32 (UInt32.toNat_ofNat_of_lt' hn) f 0 init
  else if hn : n < USize.size then uloop n n.toUSize (USize.toNat_ofNat_of_lt' hn) f 0 init
  else Nat.fold n f init

theorem uloop32_eq_fold {β : Type v} (n : Nat) (nU : UInt32) (hnU : nU.toNat = n)
    (f : (i : Nat) → i < n → β → β) :
    ∀ (k : Nat) (i : UInt32) (acc : β) (hk : i.toNat + k = n),
      uloop32 n nU hnU f i acc = Nat.fold k (fun j hj acc => f (i.toNat + j) (by lia) acc) acc
  | 0, i, acc, hk => by
    rw [uloop32]
    have h : ¬ i < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Nat.fold_zero]
  | k + 1, i, acc, hk => by
    rw [uloop32]
    have h : i < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hi : (i + 1).toNat = i.toNat + 1 := by
      have := nU.toNat_lt_size
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by lia)]
    simp only [h, ↓reduceDIte]
    rw [uloop32_eq_fold n nU hnU f k (i + 1) _ (by lia), Nat.fold_congr (Nat.add_comm k 1),
      Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    congr 1
    funext j hj acc
    congr 1
    lia

theorem uloop_eq_fold {β : Type v} (n : Nat) (nU : USize) (hnU : nU.toNat = n)
    (f : (i : Nat) → i < n → β → β) :
    ∀ (k : Nat) (i : USize) (acc : β) (hk : i.toNat + k = n),
      uloop n nU hnU f i acc = Nat.fold k (fun j hj acc => f (i.toNat + j) (by lia) acc) acc
  | 0, i, acc, hk => by
    rw [uloop]
    have h : ¬ i < nU := by rw [USize.lt_iff_toNat_lt]; lia
    simp only [h, ↓reduceDIte, Nat.fold_zero]
  | k + 1, i, acc, hk => by
    rw [uloop]
    have h : i < nU := by rw [USize.lt_iff_toNat_lt]; lia
    have hi : (i + 1).toNat = i.toNat + 1 := by
      have := nU.toNat_lt_size
      rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by lia)]
    simp only [h, ↓reduceDIte]
    rw [uloop_eq_fold n nU hnU f k (i + 1) _ (by lia), Nat.fold_congr (Nat.add_comm k 1),
      Nat.fold_add]
    simp only [Nat.fold_succ, Nat.fold_zero, Nat.add_zero]
    congr 1
    funext j hj acc
    congr 1
    lia

@[simp] theorem ufold_eq_fold {β : Type v} (n : Nat) (f : (i : Nat) → i < n → β → β) (init : β) :
    ufold n f init = Nat.fold n f init := by
  unfold ufold
  split
  · rw [uloop32_eq_fold n _ _ f n 0 init (by simp)]
    simp
  · split
    · rw [uloop_eq_fold n _ _ f n 0 init (by simp)]
      simp
    · rfl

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
  /-- Replaces the entry at a position, in place when the buffer is not shared. -/
  set (b : Buf) (i : Nat) (x : α) (h : i < size b) : Buf
  toArray_set (b : Buf) (i : Nat) (x : α) (h : i < size b) :
    toArray (set b i x h) = (toArray b).set i x (size_eq b ▸ h)

namespace Storage

/-- The storage of `α` in `Array α`. -/
@[reducible, inline] def array (α : Type u) : Storage α where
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
  set b i x h := b.set i x h
  toArray_set _ _ _ _ := rfl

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
  set b i x h := b.set i x h
  toArray_set b _ _ _ := by cases b; rfl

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

attribute [simp] toArray_empty toArray_push toArray_set

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]

@[simp] theorem get_eq' (b : Buf α) (i : Nat) (h : i < size b) :
    get b i h = (toArray b)[i]'(size_eq b ▸ h) :=
  get_eq b i h

/-- The buffer with entries `f 0, …, f (n - 1)`. -/
@[inline] def ofFn (n : Nat) (f : Fin n → α) : Buf α :=
  ufold n (fun i h b => push b (f ⟨i, h⟩)) (empty n)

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
  ufold outer (fun q hq b =>
    let r := row q hq
    ufold inner (fun l hl b => push b (f r l hl)) b)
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

@[simp] theorem size_set (b : Buf α) (i : Nat) (x : α) (h : i < size b) :
    size (set b i x h) = size b := by
  simp [size_eq]

/-- One step of `mapSame`: applies `f` to the entry at position `i`. -/
@[inline] def mapSameStep (f : α → α) (b : Buf α) (i : Nat) (hi : i < size b)
    (c : {c : Buf α // size c = size b}) : {c : Buf α // size c = size b} :=
  ⟨set c.1 i (f (get c.1 i (by rw [c.2]; exact hi))) (by rw [c.2]; exact hi),
    by rw [size_set, c.2]⟩

/-- Applies `f` to every entry, in place when the buffer is not shared: the version of `map` for
functions from a type to itself. -/
@[inline] def mapSame (f : α → α) (b : Buf α) : Buf α :=
  (ufold (size b) (mapSameStep f b) ⟨b, rfl⟩).1

theorem toArray_fold_mapSameStep (f : α → α) (b : Buf α) : ∀ (k : Nat) (hk : k ≤ size b),
    toArray (Nat.fold k (fun i h => mapSameStep f b i (by lia)) ⟨b, rfl⟩).1 =
      (toArray b).mapFinIdx fun i x _ => if i < k then f x else x
  | 0, _ => by
    apply Array.ext (by simp)
    intro i h₁ h₂
    simp
  | k + 1, hk => by
    rw [Nat.fold_succ]
    generalize hc : Nat.fold k _ _ = c
    have ih := toArray_fold_mapSameStep f b k (by lia)
    rw [hc] at ih
    apply Array.ext (by simp [mapSameStep, ih])
    intro i h₁ h₂
    simp only [mapSameStep, toArray_set, get_eq', Array.getElem_set, ih, Array.getElem_mapFinIdx]
    by_cases hik : k = i
    · subst hik
      simp
    · simp only [hik, ↓reduceIte]
      by_cases h : i < k
      · simp [h, show i < k + 1 by lia]
      · simp [h, show ¬ i < k + 1 by lia]

@[simp] theorem toArray_mapSame (f : α → α) (b : Buf α) :
    toArray (mapSame f b) = (toArray b).map f := by
  have h := toArray_fold_mapSameStep f b (size b) (Nat.le_refl _)
  rw [mapSame, ufold_eq_fold]
  rw [h]
  apply Array.ext (by simp)
  intro i h₁ h₂
  have : i < size b := by simp [size_eq] at h₁ ⊢; lia
  simp [this]

@[simp] theorem size_mapSame (f : α → α) (b : Buf α) : size (mapSame f b) = size b := by
  simp [size_eq]

/-- One step of `zipWithSame`: combines the entries at position `i`. -/
@[inline] def zipWithSameStep (f : α → β → α) (b : Buf α) (c : Buf β) (h : size b = size c)
    (i : Nat) (hi : i < size b) (d : {d : Buf α // size d = size b}) :
    {d : Buf α // size d = size b} :=
  ⟨set d.1 i (f (get d.1 i (by rw [d.2]; exact hi)) (get c i (by rw [← h]; exact hi)))
    (by rw [d.2]; exact hi), by rw [size_set, d.2]⟩

/-- Combines the entries of two buffers of the same size position by position, in place in the first
buffer when it is not shared: the version of `zipWith` for functions whose result has the type of
their first argument. -/
@[inline] def zipWithSame (f : α → β → α) (b : Buf α) (c : Buf β) (h : size b = size c) : Buf α :=
  (ufold (size b) (zipWithSameStep f b c h) ⟨b, rfl⟩).1

theorem toArray_fold_zipWithSameStep (f : α → β → α) (b : Buf α) (c : Buf β)
    (h : size b = size c) : ∀ (k : Nat) (hk : k ≤ size b),
    toArray (Nat.fold k (fun i hi => zipWithSameStep f b c h i (by lia)) ⟨b, rfl⟩).1 =
      (toArray b).mapFinIdx fun i x hi =>
        if i < k then f x ((toArray c)[i]'(by rw [← size_eq, ← h, size_eq]; exact hi))
        else x
  | 0, _ => by
    apply Array.ext (by simp)
    intro i h₁ h₂
    simp
  | k + 1, hk => by
    rw [Nat.fold_succ]
    generalize hd : Nat.fold k _ _ = d
    have ih := toArray_fold_zipWithSameStep f b c h k (by lia)
    rw [hd] at ih
    apply Array.ext (by simp [zipWithSameStep, ih])
    intro i h₁ h₂
    simp only [zipWithSameStep, toArray_set, get_eq', Array.getElem_set, ih,
      Array.getElem_mapFinIdx]
    by_cases hik : k = i
    · subst hik
      simp
    · simp only [hik, ↓reduceIte]
      by_cases h' : i < k
      · simp [h', show i < k + 1 by lia]
      · simp [h', show ¬ i < k + 1 by lia]

@[simp] theorem toArray_zipWithSame (f : α → β → α) (b : Buf α) (c : Buf β) (h : size b = size c) :
    toArray (zipWithSame f b c h) = Array.zipWith f (toArray b) (toArray c) := by
  have h₀ := toArray_fold_zipWithSameStep f b c h (size b) (Nat.le_refl _)
  rw [zipWithSame, ufold_eq_fold]
  rw [h₀]
  have h' : (toArray b).size = (toArray c).size := by rw [← size_eq, ← size_eq, h]
  apply Array.ext (by simp [h'])
  intro i h₁ h₂
  have : i < size b := by simp [size_eq] at h₁ ⊢; lia
  simp [this]

@[simp] theorem size_zipWithSame (f : α → β → α) (b : Buf α) (c : Buf β) (h : size b = size c) :
    size (zipWithSame f b c h) = size b := by
  have h' : (toArray b).size = (toArray c).size := by rw [← size_eq, ← size_eq, h]
  simp [size_eq, h']

/-! ### Rewriting a buffer row by row, in place -/

/-- `inner` divides the positions below `outer * inner` into rows. -/
theorem lt_mul_of_row {outer inner q l : Nat} (hq : q < outer) (hl : l < inner) :
    q * inner + l < outer * inner := by
  have : (q + 1) * inner ≤ outer * inner := Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at this
  lia

theorem div_row {inner q l : Nat} (hl : l < inner) : (q * inner + l) / inner = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hl, Nat.zero_add]

theorem mod_row {inner q l : Nat} (hl : l < inner) : (q * inner + l) % inner = l := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- The entry of `mapRowsSame` at position `k`: `f (row q) l x` for the old entry `x` of row `q`,
column `l`. -/
def mapRowsEntry {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (k : Nat) (hk : k < outer * inner) (x : α) : α :=
  f (row (k / inner) (div_lt_of_lt_mul' hk)) (k % inner) (mod_lt_of_lt_mul' hk) x

/-- Replaces the entry at position `q * inner + l` of `b` by `f (row q) l` of it, for `q < outer`
and `l < inner`, row by row and in place when `b` is not shared. `row q` is computed once per
row. -/
@[inline] def mapRowsSame {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (b : Buf α) (h : size b = outer * inner) : Buf α :=
  (ufold outer (fun q hq (c : {c : Buf α // size c = outer * inner}) =>
    let r := row q hq
    let base := q * inner
    ufold inner (fun l hl (c : {c : Buf α // size c = outer * inner}) =>
      ⟨set c.1 (base + l) (f r l hl (get c.1 (base + l) (by rw [c.2]; exact lt_mul_of_row hq hl)))
        (by rw [c.2]; exact lt_mul_of_row hq hl), by rw [size_set, c.2]⟩) c)
    ⟨b, h⟩).1

/-- The invariant of `mapRowsSame`: the entries before position `m` are rewritten. -/
def MapRowsInv {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (b : Buf α) (h : size b = outer * inner) (c : Buf α)
    (m : Nat) : Prop :=
  toArray c = (toArray b).mapFinIdx fun k x hk =>
    if k < m then mapRowsEntry outer inner row f k (by rw [← h, size_eq]; exact hk) x else x

theorem MapRowsInv.step {β : Type v} {outer inner : Nat} {row : (q : Nat) → q < outer → β}
    {f : β → (l : Nat) → l < inner → α → α} {b : Buf α} {h : size b = outer * inner} {c : Buf α}
    {q l : Nat} (hq : q < outer) (hl : l < inner) (hc : size c = outer * inner)
    (inv : MapRowsInv outer inner row f b h c (q * inner + l)) :
    MapRowsInv outer inner row f b h
      (set c (q * inner + l) (f (row q hq) l hl (get c (q * inner + l)
        (by rw [hc]; exact lt_mul_of_row hq hl))) (by rw [hc]; exact lt_mul_of_row hq hl))
      (q * inner + l + 1) := by
  unfold MapRowsInv at inv ⊢
  have hm := lt_mul_of_row hq hl
  apply Array.ext (by simp [inv])
  intro k h₁ h₂
  simp only [toArray_set, get_eq', Array.getElem_set, inv, Array.getElem_mapFinIdx]
  by_cases hk : q * inner + l = k
  · subst hk
    simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one]
    unfold mapRowsEntry
    have e1 := div_row (q := q) hl
    have e2 := mod_row (q := q) hl
    congr 1 <;> first | exact (e1 ▸ rfl) | skip
    · congr 1 <;> simp [e1]
    · simp [e2]
  · simp only [hk, ↓reduceIte]
    by_cases h' : k < q * inner + l
    · simp [h', show k < q * inner + l + 1 by lia]
    · simp [h', show ¬ k < q * inner + l + 1 by lia]

theorem mapRowsSame_inner {β : Type v} {outer inner : Nat} {row : (q : Nat) → q < outer → β}
    {f : β → (l : Nat) → l < inner → α → α} {b : Buf α} {h : size b = outer * inner}
    {q : Nat} (hq : q < outer) :
    ∀ (L : Nat) (hL : L ≤ inner) (c : {c : Buf α // size c = outer * inner}),
      MapRowsInv outer inner row f b h c.1 (q * inner) →
      MapRowsInv outer inner row f b h (Nat.fold L (fun l hl (c : {c : Buf α // size c = outer * inner}) =>
        (⟨set c.1 (q * inner + l) (f (row q hq) l (by lia) (get c.1 (q * inner + l)
          (by rw [c.2]; exact lt_mul_of_row hq (by lia))))
          (by rw [c.2]; exact lt_mul_of_row hq (by lia)), by rw [size_set, c.2]⟩ :
            {c : Buf α // size c = outer * inner})) c).1 (q * inner + L)
  | 0, _, c, inv => by simpa using inv
  | L + 1, hL, c, inv => by
    rw [Nat.fold_succ]
    have ih := mapRowsSame_inner hq L (by lia) c inv
    generalize Nat.fold L _ c = d at ih ⊢
    exact MapRowsInv.step hq (by lia) d.2 ih

theorem mapRowsSame_outer {β : Type v} {outer inner : Nat} {row : (q : Nat) → q < outer → β}
    {f : β → (l : Nat) → l < inner → α → α} {b : Buf α} {h : size b = outer * inner} :
    ∀ (Q : Nat) (hQ : Q ≤ outer),
      MapRowsInv outer inner row f b h (Nat.fold Q (fun q hq (c : {c : Buf α // size c = outer * inner}) =>
        Nat.fold inner (fun l hl (c : {c : Buf α // size c = outer * inner}) =>
          (⟨set c.1 (q * inner + l) (f (row q (by lia)) l hl (get c.1 (q * inner + l)
            (by rw [c.2]; exact lt_mul_of_row (by lia) hl)))
            (by rw [c.2]; exact lt_mul_of_row (by lia) hl), by rw [size_set, c.2]⟩ :
              {c : Buf α // size c = outer * inner})) c) ⟨b, h⟩).1 (Q * inner)
  | 0, _ => by
    unfold MapRowsInv
    apply Array.ext (by simp)
    intro k h₁ h₂
    simp
  | Q + 1, hQ => by
    rw [Nat.fold_succ]
    have ih := mapRowsSame_outer (row := row) (f := f) (h := h) Q (by lia)
    generalize Nat.fold Q _ _ = d at ih ⊢
    have := mapRowsSame_inner (row := row) (f := f) (h := h) (show Q < outer by lia) inner
      (Nat.le_refl _) d ih
    rwa [show Q * inner + inner = (Q + 1) * inner by rw [Nat.succ_mul]] at this

@[simp] theorem toArray_mapRowsSame {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (b : Buf α) (h : size b = outer * inner) :
    toArray (mapRowsSame outer inner row f b h) = (toArray b).mapFinIdx fun k x hk =>
      mapRowsEntry outer inner row f k (by rw [← h, size_eq]; exact hk) x := by
  have key := mapRowsSame_outer (row := row) (f := f) (h := h) outer (Nat.le_refl _)
  unfold MapRowsInv at key
  simp only [mapRowsSame, ufold_eq_fold]
  rw [key]
  apply Array.ext (by simp)
  intro k h₁ h₂
  have : k < outer * inner := by simp [← h, size_eq] at h₁ ⊢; lia
  simp [this]

@[simp] theorem size_mapRowsSame {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (b : Buf α) (h : size b = outer * inner) :
    size (mapRowsSame outer inner row f b h) = size b := by
  simp [size_eq]

/-- Folds `f` over the entries, from the first to the last. -/
@[inline] def foldl (f : δ → α → δ) (init : δ) (b : Buf α) : δ :=
  ufold (size b) (fun i h acc => f acc (get b i h)) init

/-- Folds `f` over the entries after the first one, starting from the first one, or returns `init`
if the buffer is empty. This is the order of NumPy's reductions without an initial value. -/
@[inline] def foldFirst (f : α → α → α) (init : α) (b : Buf α) : α :=
  let n := size b
  if h : 0 < n then
    ufold (n - 1) (fun i hi acc => f acc (get b (i + 1) (by lia))) (get b 0 h)
  else init

end Storage

end Numeric
