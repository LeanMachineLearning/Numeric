/-!
# Storage

`Storage α` chooses the buffer type that holds the entries of arrays of elements of type `α`.
`Float` entries live in an unboxed `FloatArray`. Every other type in this file uses `Array α`, through
`Storage.array`. Each buffer type comes with a model, `toArray`, and its operations are specified
against that model, so that proofs about arrays only ever see `Array α`.

To store a new element type `α` in arrays, declare `instance : Storage α := Storage.array α`.
-/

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
  toArray_empty _ := rfl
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
