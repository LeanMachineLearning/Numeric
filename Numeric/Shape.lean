/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

/-!
# Shapes and multi-indices

A shape is the list of the lengths of the axes of an array, outermost axis first, as in NumPy.
A multi-index `i` is valid for a shape `s`, written `InBounds i s`, when it has one entry per axis
and each entry is below the length of its axis.

Arrays store their entries in row-major (C) order. `flatIndex` sends a valid multi-index to its
position in that order and `unflattenIndex` goes back. `indices s` lists the valid multi-indices of
`s` in that order.
-/

@[expose] public section

namespace Numeric

/-- The shape of an array: the length of each axis, outermost axis first. -/
abbrev Shape := List Nat

namespace Shape

/-- The number of entries of an array of shape `s`: the product of the lengths of its axes. -/
def size (s : Shape) : Nat := s.prod

@[simp, grind =] theorem size_nil : size [] = 1 := rfl

@[simp, grind =] theorem size_cons (n : Nat) (s : Shape) : size (n :: s) = n * size s :=
  List.prod_cons

theorem size_append (s t : Shape) : size (s ++ t) = size s * size t := by
  induction s with
  | nil => simp
  | cons n s ih => simp [ih, Nat.mul_assoc]

end Shape

/-- `InBounds i s`: the list `i` is a valid multi-index for the shape `s`, that is, it has one entry
per axis of `s` and each entry is below the length of its axis. -/
def InBounds : List Nat → Shape → Prop
  | [], [] => True
  | i :: is, n :: s => i < n ∧ InBounds is s
  | _, _ => False

@[simp, grind =] theorem inBounds_nil_nil : InBounds [] [] ↔ True := Iff.rfl

@[simp, grind =] theorem inBounds_cons_cons {i n : Nat} {is : List Nat} {s : Shape} :
    InBounds (i :: is) (n :: s) ↔ i < n ∧ InBounds is s := Iff.rfl

@[simp, grind =] theorem inBounds_nil_cons {n : Nat} {s : Shape} : InBounds [] (n :: s) ↔ False :=
  Iff.rfl

@[simp, grind =] theorem inBounds_cons_nil {i : Nat} {is : List Nat} : InBounds (i :: is) [] ↔ False :=
  Iff.rfl

instance instDecidableInBounds : (i : List Nat) → (s : Shape) → Decidable (InBounds i s)
  | [], [] => isTrue trivial
  | i :: is, n :: s =>
    have := instDecidableInBounds is s
    inferInstanceAs (Decidable (i < n ∧ InBounds is s))
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun

theorem InBounds.length_eq : {i : List Nat} → {s : Shape} → InBounds i s → i.length = s.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.length_eq]

/-- An entry of a valid multi-index is below the length of its axis. -/
theorem InBounds.getElem_lt : {i : List Nat} → {s : Shape} → (h : InBounds i s) →
    (k : Nat) → (hk : k < i.length) → i[k] < s[k]'(h.length_eq ▸ hk)
  | _ :: _, _ :: _, h, 0, _ => h.1
  | _ :: _, _ :: _, h, k + 1, hk => h.2.getElem_lt k (by simpa using hk)

theorem inBounds_iff {i : List Nat} {s : Shape} :
    InBounds i s ↔ ∃ h : i.length = s.length, ∀ (k : Nat) (hk : k < i.length), i[k] < s[k] := by
  induction i generalizing s with
  | nil => cases s <;> simp
  | cons a i ih =>
    cases s with
    | nil => simp
    | cons n s =>
      simp only [inBounds_cons_cons, ih, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨ha, hl, h⟩
        refine ⟨hl, fun k hk => ?_⟩
        cases k with
        | zero => simpa using ha
        | succ k => simpa using h k (by simpa using hk)
      · rintro ⟨hl, h⟩
        refine ⟨by simpa using h 0 (by simp), hl, fun k hk => ?_⟩
        have := h (k + 1) (by simpa using hk)
        simp only [List.getElem_cons_succ] at this
        exact this

theorem inBounds_append {i j : List Nat} {s t : Shape} (hi : InBounds i s) (hj : InBounds j t) :
    InBounds (i ++ j) (s ++ t) := by
  induction i generalizing s with
  | nil => cases s <;> simp_all
  | cons a i ih =>
    cases s with
    | nil => simp at hi
    | cons n s => exact ⟨hi.1, ih hi.2⟩

theorem InBounds.append_left {i j : List Nat} {s t : Shape} (h : InBounds (i ++ j) (s ++ t))
    (hl : i.length = s.length) : InBounds i s := by
  induction i generalizing s with
  | nil => cases s <;> simp_all
  | cons a i ih =>
    cases s with
    | nil => simp at hl
    | cons n s => exact ⟨h.1, ih h.2 (by simpa using hl)⟩

theorem InBounds.append_right {i j : List Nat} {s t : Shape} (h : InBounds (i ++ j) (s ++ t))
    (hl : i.length = s.length) : InBounds j t := by
  induction i generalizing s with
  | nil => cases s <;> simp_all
  | cons a i ih =>
    cases s with
    | nil => simp at hl
    | cons n s => exact ih h.2 (by simpa using hl)

/-- The only valid multi-index of a shape whose axes all have length one is the list of zeros. -/
theorem InBounds.eq_replicate_zero {i : List Nat} {k : Nat} (h : InBounds i (List.replicate k 1)) :
    i = List.replicate k 0 := by
  induction k generalizing i with
  | zero => cases i <;> simp_all [List.replicate]
  | succ k ih =>
    cases i with
    | nil => simp [List.replicate] at h
    | cons a i =>
      simp only [List.replicate, inBounds_cons_cons] at h
      simp [List.replicate, ih h.2]
      lia

theorem inBounds_replicate_zero (k : Nat) {n : Nat} (hn : 0 < n) :
    InBounds (List.replicate k 0) (List.replicate k n) := by
  induction k with
  | zero => simp
  | succ k ih => exact ⟨hn, ih⟩

/-- Replacing a coordinate by a position below `n` gives a valid multi-index of the shape whose
length along that axis is `n`. -/
theorem InBounds.set : {i : List Nat} → {s : Shape} → InBounds i s → {k x n : Nat} → x < n →
    InBounds (i.set k x) (s.set k n)
  | [], [], _, _, _, _, _ => trivial
  | _ :: _, _ :: _, h, 0, _, _, hx => ⟨hx, h.2⟩
  | _ :: _, _ :: _, h, _ + 1, _, _, hx => ⟨h.1, InBounds.set h.2 hx⟩
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim

theorem InBounds.set_set {i : List Nat} {s : Shape} {k m x n : Nat} (h : InBounds i (s.set k m))
    (hx : x < n) : InBounds (i.set k x) (s.set k n) := by
  have := h.set (k := k) hx
  rwa [List.set_set] at this

theorem InBounds.eraseIdx : {i : List Nat} → {s : Shape} → InBounds i s → (k : Nat) →
    InBounds (i.eraseIdx k) (s.eraseIdx k)
  | [], [], _, _ => by simp
  | _ :: _, _ :: _, h, 0 => by simpa using h.2
  | _ :: _, _ :: _, h, k + 1 => by simpa using ⟨h.1, InBounds.eraseIdx h.2 k⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

namespace Shape

/-- The position of the multi-index `i` in the row-major enumeration of the valid multi-indices of
`s`. -/
def flatIndex : Shape → List Nat → Nat
  | _ :: s, i :: is => i * size s + flatIndex s is
  | _, _ => 0

@[simp] theorem flatIndex_nil_left (i : List Nat) : flatIndex [] i = 0 := by
  cases i <;> rfl

@[simp] theorem flatIndex_nil_right (s : Shape) : flatIndex s [] = 0 := by
  cases s <;> rfl

@[simp] theorem flatIndex_cons_cons (n : Nat) (s : Shape) (i : Nat) (is : List Nat) :
    flatIndex (n :: s) (i :: is) = i * size s + flatIndex s is := rfl

theorem flatIndex_lt {s : Shape} {i : List Nat} (h : InBounds i s) : flatIndex s i < size s := by
  induction s generalizing i with
  | nil => cases i <;> simp_all
  | cons n s ih =>
    cases i with
    | nil => simp at h
    | cons a i =>
      have h₁ : flatIndex s i < size s := ih h.2
      have h₂ : (a + 1) * size s ≤ n * size s := Nat.mul_le_mul_right _ h.1
      simp only [flatIndex_cons_cons, size_cons]
      rw [Nat.succ_mul] at h₂
      lia

/-- The row-major position in `s ++ t` of the multi-index `i ++ j`. -/
theorem flatIndex_append {s t : Shape} {i j : List Nat} (h : i.length = s.length) :
    flatIndex (s ++ t) (i ++ j) = flatIndex s i * size t + flatIndex t j := by
  induction s generalizing i with
  | nil => cases i <;> simp_all
  | cons n s ih =>
    cases i with
    | nil => simp at h
    | cons x i =>
      simp only [List.cons_append, flatIndex_cons_cons, ih (by simpa using h), size_append]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The multi-index at position `k` in the row-major enumeration of the valid multi-indices of
`s`. -/
def unflattenIndex : Shape → Nat → List Nat
  | [], _ => []
  | _ :: s, k => k / size s :: unflattenIndex s (k % size s)

@[simp] theorem unflattenIndex_nil (k : Nat) : unflattenIndex [] k = [] := rfl

@[simp] theorem unflattenIndex_cons (n : Nat) (s : Shape) (k : Nat) :
    unflattenIndex (n :: s) k = k / size s :: unflattenIndex s (k % size s) := rfl

@[simp] theorem length_unflattenIndex (s : Shape) (k : Nat) : (unflattenIndex s k).length = s.length := by
  induction s generalizing k <;> simp_all

theorem size_pos_of_lt {s : Shape} {k : Nat} (h : k < size s) : 0 < size s := by lia

theorem inBounds_unflattenIndex {s : Shape} {k : Nat} (h : k < size s) :
    InBounds (unflattenIndex s k) s := by
  induction s generalizing k with
  | nil => simp
  | cons n s ih =>
    simp only [size_cons] at h
    have hs : 0 < size s := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at h)
    exact ⟨(Nat.div_lt_iff_lt_mul hs).2 h, ih (Nat.mod_lt _ hs)⟩

theorem flatIndex_unflattenIndex {s : Shape} {k : Nat} (h : k < size s) :
    flatIndex s (unflattenIndex s k) = k := by
  induction s generalizing k with
  | nil => simp at h; simp [h]
  | cons n s ih =>
    simp only [size_cons] at h
    have hs : 0 < size s := Nat.pos_of_ne_zero (by rintro h0; simp [h0] at h)
    simp [ih (Nat.mod_lt _ hs), Nat.div_add_mod']

theorem unflattenIndex_flatIndex {s : Shape} {i : List Nat} (h : InBounds i s) :
    unflattenIndex s (flatIndex s i) = i := by
  induction s generalizing i with
  | nil => cases i <;> simp_all
  | cons n s ih =>
    cases i with
    | nil => simp at h
    | cons a i =>
      have hi : flatIndex s i < size s := flatIndex_lt h.2
      have hs : 0 < size s := by lia
      simp only [flatIndex_cons_cons, unflattenIndex_cons, List.cons.injEq]
      constructor
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hi, Nat.zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, ih h.2]

theorem flatIndex_injective {s : Shape} {i j : List Nat} (hi : InBounds i s) (hj : InBounds j s)
    (h : flatIndex s i = flatIndex s j) : i = j := by
  rw [← unflattenIndex_flatIndex hi, ← unflattenIndex_flatIndex hj, h]

/-- The valid multi-indices of the shape `s`, in row-major order. -/
def indices (s : Shape) : List (List Nat) :=
  (List.range (size s)).map (unflattenIndex s)

@[simp] theorem length_indices (s : Shape) : (indices s).length = size s := by
  simp [indices]

theorem getElem_indices (s : Shape) (k : Nat) (h : k < (indices s).length) :
    (indices s)[k] = unflattenIndex s k := by
  simp [indices]

theorem mem_indices {s : Shape} {i : List Nat} : i ∈ indices s ↔ InBounds i s := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact inBounds_unflattenIndex hk
  · intro h
    exact ⟨flatIndex s i, flatIndex_lt h, unflattenIndex_flatIndex h⟩

theorem nodup_indices (s : Shape) : (indices s).Nodup := by
  unfold indices List.Nodup
  rw [List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun {a b} ha hb hab heq => hab ?_
  rw [List.mem_range] at ha hb
  rw [← flatIndex_unflattenIndex ha, ← flatIndex_unflattenIndex hb, heq]

end Shape

end Numeric
