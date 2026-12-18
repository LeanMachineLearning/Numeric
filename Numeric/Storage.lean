/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.ForLean.Fold
public import Numeric.ForLean.ByteArray
import all Init.Data.FloatArray.Basic

/-!
# Storage

`Storage α` chooses the buffer type that holds the entries of arrays of elements of type `α`.
`Float` entries live in an unboxed `FloatArray`; `UInt8`, `Int8` and `Bool` entries in a `ByteArray`,
one byte each. Every other type in this file uses `Array α`, through `Storage.array`. Each buffer type
comes with a model, `toArray`, and its operations are specified against that model, so that proofs
about arrays only ever see `Array α`.

`ofFn` and `ofFn2`, which build most buffers, push the entries one by one, or, for the buffer types
with `fill` (the byte buffers, whose `push` is a call into the runtime), write them in place into a
buffer from `replicate`.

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

/-! ### Byte buffers

`ByteArray.push` is a call into the runtime, but `ByteArray.set` an inline store: a byte buffer is
built faster by writing its entries into a buffer of the right size. `replicateBytes n x` makes
such a buffer with a few copies of memory (`ByteArray.copySlice`) instead of `n` pushes, and
`appendBytes` copies a contiguous block in one call. -/

/-- Appends to `b` a copy of its first bytes, as many as it has but not more than `n` minus its
size, until it has `n` bytes: its size doubles at each step. Returns `b` if it is empty. -/
def growBytes (n : Nat) (b : ByteArray) : ByteArray :=
  if 0 < b.size ∧ b.size < n then
    growBytes n (b.copySlice 0 b b.size (min b.size (n - b.size)))
  else b
termination_by n - b.size
decreasing_by rw [ByteArray.size_copySlice_size]; lia

/-- Appends copies of `p` to `b`, the last one cut, until `b` has `n` bytes. Returns `b` if `p` is
empty. -/
def appendCopies (n : Nat) (p b : ByteArray) : ByteArray :=
  if 0 < p.size ∧ b.size < n then
    appendCopies n p (p.copySlice 0 b b.size (min p.size (n - b.size)))
  else b
termination_by n - b.size
decreasing_by rw [ByteArray.size_copySlice_size]; lia

/-- `n` copies of the byte `x`. Up to 64 bytes are pushed one by one, then doubled up to 4096
bytes (`growBytes`), then copied until there are `n` bytes (`appendCopies`). -/
def replicateBytes (n : Nat) (x : UInt8) : ByteArray :=
  let seed := ufold (min n 64) (fun _ _ b => b.push x) (ByteArray.emptyWithCapacity (min n 64))
  if n ≤ 4096 then growBytes n seed
  else appendCopies n (growBytes 4096 seed) (ByteArray.emptyWithCapacity n)

/-- Copying the first `k ≤ b.size` bytes of `b`, all equal to `x`, to its end gives `b.size + k`
copies of `x`. -/
theorem data_copySlice_replicate {x : UInt8} {p b : ByteArray}
    (hp : p.data = Array.replicate p.size x) (hb : b.data = Array.replicate b.size x) (k : Nat)
    (hk : k ≤ p.size) :
    (p.copySlice 0 b b.size k).data = Array.replicate (p.copySlice 0 b b.size k).size x ∧
      (p.copySlice 0 b b.size k).size = b.size + k := by
  have hs : (p.copySlice 0 b b.size k).size = b.size + k := by
    rw [ByteArray.size_copySlice_size]; lia
  refine ⟨?_, hs⟩
  rw [hs, ByteArray.data_copySlice_size, hp, hb, Array.extract_replicate,
    Array.replicate_append_replicate]
  congr 1
  lia

theorem data_growBytes (n : Nat) (x : UInt8) (b : ByteArray) :
    b.data = Array.replicate b.size x → 0 < b.size →
      (growBytes n b).data = Array.replicate (max n b.size) x := by
  fun_induction growBytes n b with
  | case1 b h ih =>
    intro hb _
    obtain ⟨hd, hs⟩ := data_copySlice_replicate hb hb _ (Nat.min_le_left _ _)
    rw [ih hd (by rw [hs]; lia), hs]
    congr 1
    lia
  | case2 b h =>
    intro hb h0
    rw [hb]
    congr 1
    lia

theorem data_appendCopies (n : Nat) (x : UInt8) (p : ByteArray)
    (hp : p.data = Array.replicate p.size x) (hp0 : 0 < p.size) (b : ByteArray) :
    b.data = Array.replicate b.size x →
      (appendCopies n p b).data = Array.replicate (max n b.size) x := by
  fun_induction appendCopies n p b with
  | case1 b h ih =>
    intro hb
    obtain ⟨hd, hs⟩ := data_copySlice_replicate hp hb _ (Nat.min_le_left _ _)
    rw [ih hd, hs]
    congr 1
    lia
  | case2 b h =>
    intro hb
    rw [hb]
    congr 1
    lia

@[simp] theorem data_replicateBytes (n : Nat) (x : UInt8) :
    (replicateBytes n x).data = Array.replicate n x := by
  have hseed := Nat.toArray_fold_push_eq_append_replicate ByteArray.data ByteArray.push
    (fun _ _ => rfl) x (min n 64) (ByteArray.emptyWithCapacity (min n 64))
  rw [show (ByteArray.emptyWithCapacity (min n 64)).data = #[] from rfl, Array.empty_append,
    ← ufold_eq_fold] at hseed
  unfold replicateBytes
  dsimp only
  generalize ufold (min n 64) _ _ = seed at hseed ⊢
  have hs : seed.size = min n 64 := by rw [← ByteArray.size_data, hseed, Array.size_replicate]
  split
  · by_cases h0 : n = 0
    · subst h0
      unfold growBytes
      simp [hs, hseed]
    · rw [data_growBytes n x seed (by rw [hseed, hs]) (by lia), hs]
      congr 1
      lia
  · have hg := data_growBytes 4096 x seed (by rw [hseed, hs]) (by lia)
    have hgs : (growBytes 4096 seed).size = 4096 := by
      rw [← ByteArray.size_data, hg, Array.size_replicate, hs]; lia
    rw [data_appendCopies n x _ (by rw [hg, hgs, hs]; congr 1; lia) (by lia) _ rfl,
      show (ByteArray.emptyWithCapacity n).size = 0 from rfl]
    congr 1
    lia

/-- Appends the `len` bytes of `src` from position `start` on: pushed one by one up to 8 bytes
(a single one without a loop), copied by `ByteArray.copySlice` (a call into the runtime and a
`memmove`) beyond. -/
@[inline] def appendBytes (acc src : ByteArray) (start len : Nat) (h : start + len ≤ src.size) :
    ByteArray :=
  if hl : len = 1 then acc.push (src.get start (by lia))
  else if len ≤ 8 then ufold len (fun l hl acc => acc.push (src.get (start + l) (by lia))) acc
  else src.copySlice start acc acc.size len false

theorem data_appendBytes (acc src : ByteArray) (start len : Nat) (h : start + len ≤ src.size) :
    (appendBytes acc src start len h).data =
      acc.data ++ Array.ofFn (fun l : Fin len => src.data[start + l.val]'(by simp; lia)) := by
  unfold appendBytes
  split
  · subst len
    simp only [ByteArray.data_push, Array.ofFn_succ, Array.ofFn_zero, Array.push_eq_append]
    rfl
  split
  · rw [ufold_eq_fold]
    exact Nat.toArray_fold_push_eq_append_ofFn ByteArray.data ByteArray.push (fun _ _ => rfl) len
      (fun l => src.get (start + l.val) (by lia)) acc
  · exact ByteArray.data_copySlice_size_eq_ofFn src start acc len false h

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
  /-- The entry at a `USize` position: `get` without converting the position to a `Nat`, for the
  hot loops. -/
  uget (b : Buf) (i : USize) (h : i.toNat < size b) : α := get b i.toNat h
  uget_eq (b : Buf) (i : USize) (h : i.toNat < size b) : uget b i h = get b i.toNat h := by
    intros; rfl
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
  /-- Appends the `len` entries of `src` from position `start` on: pushed one by one, or, for the
  byte buffers, copied as a block of memory (`appendBytes`). -/
  appendSlice (acc src : Buf) (start len : Nat) (h : start + len ≤ size src) : Buf
  toArray_appendSlice (acc src : Buf) (start len : Nat) (h : start + len ≤ size src) :
    toArray (appendSlice acc src start len h) = toArray acc ++
      Array.ofFn (fun l : Fin len => (toArray src)[start + l.val]'(by rw [← size_eq]; lia))
  /-- `n` copies of `x`. Where `fill` is true, `ofFn` and `ofFn2` write their entries into it. -/
  replicate (n : Nat) (x : α) : Buf
  toArray_replicate (n : Nat) (x : α) : toArray (replicate n x) = Array.replicate n x
  /-- Whether `ofFn` and `ofFn2` build a buffer by writing its entries with `set` into `replicate`
  instead of pushing them. This is faster where `push` is a call into the runtime but `set` an
  inline store, and `replicate` is fast: for the byte buffers. -/
  fill : Bool := false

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
  uget b i h := b.uget i h
  uget_eq _ _ _ := rfl
  empty c := Array.emptyWithCapacity c
  toArray_empty _ := rfl
  push := Array.push
  toArray_push _ _ := rfl
  set b i x h := b.set i x h
  toArray_set _ _ _ _ := rfl
  appendSlice acc src start len h :=
    if hl : len = 1 then acc.push src[start]
    else ufold len (fun l hl acc => acc.push src[start + l]) acc
  toArray_appendSlice acc src start len h := by
    split
    · subst len
      simp [Array.ofFn_succ]
    · rw [ufold_eq_fold]
      exact Nat.toArray_fold_push_eq_append_ofFn id Array.push (fun _ _ => rfl) len
        (fun l => src[start + l.val]) acc
  replicate := Array.replicate
  toArray_replicate _ _ := rfl

instance : Storage Float where
  Buf := FloatArray
  toArray := FloatArray.data
  ext {b c} h := by cases b; cases c; simp_all
  size := FloatArray.size
  size_eq b := by cases b; rfl
  get b i h := b.get i h
  get_eq b _ _ := by cases b; rfl
  uget b i h := b.uget i h
  uget_eq b _ _ := by cases b; rfl
  empty c := FloatArray.emptyWithCapacity c
  toArray_empty _ := by simp [FloatArray.emptyWithCapacity]
  push := FloatArray.push
  toArray_push b _ := by cases b; rfl
  set b i x h := b.set i x h
  toArray_set b _ _ _ := by cases b; rfl
  appendSlice acc src start len h :=
    if hl : len = 1 then acc.push (src.get start (by lia))
    else ufold len (fun l hl acc => acc.push (src.get (start + l) (by lia))) acc
  toArray_appendSlice acc src start len h := by
    split
    · subst len
      cases acc; cases src
      simp only [FloatArray.push, FloatArray.get, Array.ofFn_succ, Array.ofFn_zero]
      rfl
    · rw [ufold_eq_fold]
      have := Nat.toArray_fold_push_eq_append_ofFn FloatArray.data FloatArray.push
        (fun b _ => by cases b; rfl) len (fun l => src.get (start + l.val) (by lia)) acc
      rw [this]
      congr 1
  replicate n x := ⟨Array.replicate n x⟩
  toArray_replicate _ _ := rfl


/-! The byte buffers: `UInt8`, `Int8` and `Bool` entries, one byte each, in a `ByteArray`. -/

/-- `UInt8` entries in a `ByteArray`. -/
instance : Storage UInt8 where
  Buf := ByteArray
  toArray := ByteArray.data
  ext := ByteArray.ext
  size := ByteArray.size
  size_eq _ := ByteArray.size_data.symm
  get b i h := b.get i h
  get_eq b _ _ := by cases b; rfl
  uget b i h := b.uget i h
  uget_eq b _ _ := by cases b; rfl
  empty c := ByteArray.emptyWithCapacity c
  toArray_empty _ := rfl
  push := ByteArray.push
  toArray_push _ _ := rfl
  set b i x h := b.set i x h
  toArray_set b _ _ _ := by cases b; rfl
  appendSlice := appendBytes
  toArray_appendSlice := data_appendBytes
  replicate := replicateBytes
  toArray_replicate := data_replicateBytes
  fill := true

/-- `Int8` entries in a `ByteArray`, as the `UInt8`s with the same bits. -/
instance : Storage Int8 where
  Buf := ByteArray
  toArray b := b.data.map UInt8.toInt8
  ext {b c} h := ByteArray.ext (by
    simpa [Array.map_map, Function.comp_def] using congrArg (Array.map Int8.toUInt8) h)
  size := ByteArray.size
  size_eq _ := by simp
  get b i h := (b.get i h).toInt8
  get_eq b _ _ := by cases b; simp [ByteArray.get]
  uget b i h := (b.uget i h).toInt8
  uget_eq b _ _ := by cases b; rfl
  empty c := ByteArray.emptyWithCapacity c
  toArray_empty c := by simp [show (ByteArray.emptyWithCapacity c).data = #[] from rfl]
  push b x := b.push x.toUInt8
  toArray_push _ _ := by simp
  set b i x h := b.set i x.toUInt8 h
  toArray_set b _ _ _ := by simp [Array.map_set]
  appendSlice := appendBytes
  toArray_appendSlice acc src start len h := by
    simp only [data_appendBytes acc src start len h, Array.map_append]
    congr 1
    apply Array.ext (by simp)
    intro _ _ _
    simp
  replicate n x := replicateBytes n x.toUInt8
  toArray_replicate _ _ := by simp
  fill := true

/-- `Bool` entries in a `ByteArray` whose bytes are `0` (`false`) or `1` (`true`). -/
instance : Storage Bool where
  Buf := {b : ByteArray // ∀ y ∈ b.data, y ≤ 1}
  toArray b := b.1.data.map (· == 1)
  ext {b c} h := by
    apply Subtype.ext
    apply ByteArray.ext
    apply Array.ext (by simpa using congrArg Array.size h)
    intro i hb hc
    have e := congrArg (fun xs => xs[i]?) h
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem hc,
      Option.map_some, Option.some.injEq] at e
    rcases UInt8.eq_zero_or_eq_one_of_le_one (b.2 _ (Array.getElem_mem hb)) with h1 | h1 <;>
      rcases UInt8.eq_zero_or_eq_one_of_le_one (c.2 _ (Array.getElem_mem hc)) with h2 | h2 <;>
      simp_all
  size b := b.1.size
  size_eq _ := by simp
  get b i h := b.1.get i h == 1
  get_eq b _ _ := by obtain ⟨⟨b⟩, _⟩ := b; simp [ByteArray.get]
  uget b i h := b.1.uget i h == 1
  uget_eq b _ _ := by obtain ⟨⟨b⟩, _⟩ := b; rfl
  empty c := ⟨ByteArray.emptyWithCapacity c, by
    intro y hy
    simp [show (ByteArray.emptyWithCapacity c).data = #[] from rfl] at hy⟩
  toArray_empty c := by simp [show (ByteArray.emptyWithCapacity c).data = #[] from rfl]
  push b x := ⟨b.1.push x.toUInt8, by
    intro y hy
    rcases Array.mem_push.1 hy with hy | hy
    · exact b.2 y hy
    · subst hy; cases x <;> decide⟩
  toArray_push b x := by cases x <;> simp [Bool.toUInt8]
  set b i x h := ⟨b.1.set i x.toUInt8 h, by
    intro y hy
    rw [ByteArray.data_set] at hy
    rcases Array.mem_or_eq_of_mem_set hy with hy | hy
    · exact b.2 y hy
    · subst hy; cases x <;> decide⟩
  toArray_set b i x _ := by cases x <;> simp [Array.map_set, Bool.toUInt8]
  appendSlice acc src start len h := ⟨appendBytes acc.1 src.1 start len h, by
    intro y hy
    rw [data_appendBytes] at hy
    rcases Array.mem_append.1 hy with hy | hy
    · exact acc.2 y hy
    · obtain ⟨l, rfl⟩ := Array.mem_ofFn.1 hy
      exact src.2 _ (Array.getElem_mem _)⟩
  toArray_appendSlice acc src start len h := by
    simp only [data_appendBytes, Array.map_append]
    congr 1
    apply Array.ext (by simp)
    intro _ _ _
    simp
  replicate n x := ⟨replicateBytes n x.toUInt8, by
    intro y hy
    rw [data_replicateBytes, Array.mem_replicate] at hy
    rw [hy.2]; cases x <;> decide⟩
  toArray_replicate _ x := by cases x <;> simp [Bool.toUInt8]
  fill := true

instance : Storage Float32 := array Float32
instance : Storage Nat := array Nat
instance : Storage Int := array Int
instance : Storage Rat := array Rat
instance : Storage UInt16 := array UInt16
instance : Storage UInt32 := array UInt32
instance : Storage UInt64 := array UInt64
instance : Storage Int16 := array Int16
instance : Storage Int32 := array Int32
instance : Storage Int64 := array Int64

attribute [simp] toArray_empty toArray_push toArray_set toArray_replicate

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x} [Storage α] [Storage β] [Storage γ]

@[simp] theorem get_eq' (b : Buf α) (i : Nat) (h : i < size b) :
    get b i h = (toArray b)[i]'(size_eq b ▸ h) :=
  get_eq b i h

@[simp] theorem size_set (b : Buf α) (i : Nat) (x : α) (h : i < size b) :
    size (set b i x h) = size b := by
  simp [size_eq]

@[simp] theorem size_replicate (n : Nat) (x : α) : size (replicate n x) = n := by
  simp [size_eq, toArray_replicate]

/-! ### Rewriting a buffer row by row, in place -/

/-- The entry of `mapRowsSame` at position `k`: `f (row q) l x` for the old entry `x` of row `q`,
column `l`. -/
def mapRowsEntry {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (k : Nat) (hk : k < outer * inner) (x : α) : α :=
  f (row (k / inner) (Nat.div_lt_of_lt_mul' hk)) (k % inner) (Nat.mod_lt_of_lt_mul hk) x

/-- Replaces the entry at position `q * inner + l` of `b` by `f (row q) l` of it, for `q < outer`
and `l < inner`, row by row and in place when `b` is not shared. `row q` is computed once per
row. -/
@[inline] def mapRowsSame {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α → α) (b : Buf α) (h : size b = outer * inner) : Buf α :=
  (ufold outer (fun q hq (c : {c : Buf α // size c = outer * inner}) =>
    let r := row q hq
    let base := q * inner
    ufold inner (fun l hl (c : {c : Buf α // size c = outer * inner}) =>
      ⟨set c.1 (base + l) (f r l hl (get c.1 (base + l) (by rw [c.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl)))
        (by rw [c.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl), by rw [size_set, c.2]⟩) c)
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
        (by rw [hc]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl))) (by rw [hc]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq hl))
      (q * inner + l + 1) := by
  unfold MapRowsInv at inv ⊢
  have hm := Nat.mul_add_lt_mul_of_lt_of_lt' hq hl
  apply Array.ext (by simp [inv])
  intro k h₁ h₂
  simp only [toArray_set, get_eq', Array.getElem_set, inv, Array.getElem_mapFinIdx]
  by_cases hk : q * inner + l = k
  · subst hk
    simp only [↓reduceIte, Nat.lt_irrefl, Nat.lt_add_one]
    unfold mapRowsEntry
    have e1 := Nat.mul_add_div_of_lt (a := q) hl
    have e2 := Nat.mul_add_mod_of_lt (a := q) hl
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
          (by rw [c.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq (by lia))))
          (by rw [c.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt' hq (by lia)), by rw [size_set, c.2]⟩ :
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
            (by rw [c.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt' (by lia) hl)))
            (by rw [c.2]; exact Nat.mul_add_lt_mul_of_lt_of_lt' (by lia) hl), by rw [size_set, c.2]⟩ :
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

/-- One step of `setAll`: writes `f i` at position `i`. -/
@[inline] def setAllStep (n : Nat) (f : Fin n → α) (i : Nat) (hi : i < n)
    (c : {c : Buf α // size c = n}) : {c : Buf α // size c = n} :=
  ⟨set c.1 i (f ⟨i, hi⟩) (by rw [c.2]; exact hi), by rw [size_set, c.2]⟩

/-- Writes `f i` at each position `i < n` of `b`, which has `n` entries, in place when `b` is not
shared. -/
@[inline] def setAll (n : Nat) (f : Fin n → α) (b : Buf α) (hb : size b = n) : Buf α :=
  (ufold n (setAllStep n f) ⟨b, hb⟩).1

theorem toArray_fold_setAllStep (n : Nat) (f : Fin n → α) (b : Buf α) (hb : size b = n) :
    ∀ (k : Nat) (hk : k ≤ n),
    toArray (Nat.fold k (fun i hi => setAllStep n f i (by lia)) ⟨b, hb⟩).1 =
      (toArray b).mapFinIdx fun i x _ => if h : i < k then f ⟨i, by lia⟩ else x
  | 0, _ => by
    apply Array.ext (by simp)
    intro i h₁ h₂
    simp
  | k + 1, hk => by
    rw [Nat.fold_succ]
    generalize hc : Nat.fold k _ _ = c
    have ih := toArray_fold_setAllStep n f b hb k (by lia)
    rw [hc] at ih
    apply Array.ext (by simp [setAllStep, ih])
    intro i h₁ h₂
    simp only [setAllStep, toArray_set, Array.getElem_set, ih, Array.getElem_mapFinIdx]
    by_cases hik : k = i
    · subst hik
      simp
    · simp only [hik, ↓reduceIte]
      by_cases h : i < k
      · simp [h, show i < k + 1 by lia]
      · simp [h, show ¬ i < k + 1 by lia]

@[simp] theorem toArray_setAll (n : Nat) (f : Fin n → α) (b : Buf α) (hb : size b = n) :
    toArray (setAll n f b hb) = Array.ofFn f := by
  have h := toArray_fold_setAllStep n f b hb n (Nat.le_refl _)
  rw [setAll, ufold_eq_fold, h]
  apply Array.ext (by simp [← size_eq, hb])
  intro i h₁ h₂
  simp only [Array.size_ofFn] at h₂
  simp [h₂]

theorem toArray_fold_push : ∀ (n : Nat) (f : Fin n → α) (b : Buf α),
    toArray (Nat.fold n (fun i h b => push b (f ⟨i, h⟩)) b) = toArray b ++ Array.ofFn f
  | 0, f, b => by simp
  | n + 1, f, b => by
    have ih := toArray_fold_push n (fun i => f i.castSucc) b
    simp only [Fin.castSucc_mk] at ih
    rw [Nat.fold_succ, toArray_push, ih, Array.ofFn_succ, Array.push_eq_append,
      Array.push_eq_append, Array.append_assoc]

/-- The buffer with entries `f 0, …, f (n - 1)`: written into `replicate n (f 0)` where the buffer
type has `fill`, pushed one by one otherwise. -/
@[inline] def ofFn (n : Nat) (f : Fin n → α) : Buf α :=
  match fill α with
  | true => if h : 0 < n then setAll n f (replicate n (f ⟨0, h⟩)) (size_replicate ..) else empty 0
  | false => ufold n (fun i h b => push b (f ⟨i, h⟩)) (empty n)

@[simp] theorem toArray_ofFn (n : Nat) (f : Fin n → α) : toArray (ofFn n f) = Array.ofFn f := by
  unfold ofFn
  split
  · split
    · simp
    · obtain rfl : n = 0 := by lia
      simp
  · simp [toArray_fold_push]

@[simp] theorem size_ofFn (n : Nat) (f : Fin n → α) : size (ofFn n f) = n := by
  simp [size_eq]

theorem toArray_fold_push' (n : Nat) (f : (i : Nat) → i < n → α) (b : Buf α) :
    toArray (Nat.fold n (fun i h b => push b (f i h)) b) =
      toArray b ++ Array.ofFn (fun i : Fin n => f i.val i.isLt) :=
  toArray_fold_push n (fun i => f i.val i.isLt) b

/-- The buffer with entries `f (row q) l` for `q < outer` and `l < inner`, in the order of
`q * inner + l`: `outer` rows of `inner` entries, built row by row. `row q` is computed once per row.
Where the buffer type has `fill`, the entries are written into `replicate` (`mapRowsSame`), else
pushed one by one. -/
@[inline] def ofFn2 {β : Type v} (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α) : Buf α :=
  match fill α with
  | true =>
    if h : 0 < outer ∧ 0 < inner then
      mapRowsSame outer inner row (fun r l hl _ => f r l hl)
        (replicate (outer * inner) (f (row 0 h.1) 0 h.2)) (size_replicate ..)
    else empty 0
  | false =>
    ufold outer (fun q hq b =>
      let r := row q hq
      ufold inner (fun l hl b => push b (f r l hl)) b)
      (empty (outer * inner))

theorem toArray_fold_rows {β : Type v} : ∀ (outer inner : Nat) (row : (q : Nat) → q < outer → β)
    (f : β → (l : Nat) → l < inner → α) (b : Buf α),
    toArray (Nat.fold outer (fun q hq b => Nat.fold inner (fun l hl b => push b (f (row q hq) l hl)) b) b) =
      toArray b ++ Array.ofFn (fun k : Fin (outer * inner) =>
        f (row (k / inner) (Nat.div_lt_of_lt_mul' k.isLt)) (k % inner) (Nat.mod_lt_of_lt_mul k.isLt))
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
      f (row (k / inner) (Nat.div_lt_of_lt_mul' k.isLt)) (k % inner) (Nat.mod_lt_of_lt_mul k.isLt)) := by
  unfold ofFn2
  split
  · split
    · rw [toArray_mapRowsSame]
      apply Array.ext (by simp)
      intro k h₁ h₂
      simp [mapRowsEntry]
    · rename_i h
      have h0 : outer * inner = 0 := by
        rcases Nat.eq_zero_or_pos outer with h' | h'
        · simp [h']
        · rcases Nat.eq_zero_or_pos inner with h'' | h''
          · simp [h'']
          · exact absurd ⟨h', h''⟩ h
      apply Array.ext (by simp [h0])
      intro k h₁ h₂
      simp at h₁
  · simp [toArray_fold_rows]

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
