/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.ForLean.List
public import Numeric.ForLean.Array

/-!
# Folds

Facts about `Nat.fold`, `Fin.foldl` and the folds over lists and arrays.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core and the other files of `Numeric/ForLean`. They are named in
core's namespaces (`Nat` for `Nat.fold`, `Fin`, `List` and `Array` for the other folds), as
candidates for Lean core.
-/

@[expose] public section

universe u v w x

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

namespace Nat

/-- The fold with `&&` of the tests `lo ≤ xs[i] ∧ xs[i] < hi` over the positions `i < k` is true
exactly when all these tests hold. -/
theorem fold_and_le_and_lt_eq_true_iff (xs : Array Int) (lo hi : Int) :
    ∀ (k : Nat) (hk : k ≤ xs.size),
    Nat.fold k (fun i h acc =>
        acc && (decide (lo ≤ xs[i]'(by lia)) && decide (xs[i]'(by lia) < hi))) true = true ↔
      ∀ i (hi' : i < k), lo ≤ xs[i]'(by lia) ∧ xs[i]'(by lia) < hi
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Nat.fold_succ, Bool.and_eq_true, fold_and_le_and_lt_eq_true_iff xs lo hi k (by lia)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩ i hi'
      by_cases hik : i < k
      · exact h1 i hik
      · have : i = k := by lia
        subst this
        exact h2
    · intro h
      exact ⟨fun i hi' => h i (by lia), h k (by lia)⟩

/-- Pushing the positions `i < n` where `xs[i]` is true lists the positions of the true entries
among the first `n`. -/
theorem toList_fold_ite_push (xs : Array Bool) : ∀ (n : Nat) (hn : n ≤ xs.size),
    (Nat.fold n (fun i hi acc => if xs[i]'(by lia) then acc.push i else acc) #[]).toList =
      ((xs.toList.take n).zipIdx.filter (·.1)).map (·.2)
  | 0, _ => by simp
  | n + 1, hn => by
    rw [Nat.fold_succ, List.take_add_one, List.zipIdx_append]
    have ih := toList_fold_ite_push xs n (by lia)
    have hl : (xs.toList.take n).length = n := by simp; lia
    have hx : xs.toList[n]? = some xs[n] := by simp [show n < xs.size by lia]
    rw [hx, Option.toList_some, List.zipIdx_singleton, hl, Nat.zero_add, List.filter_append,
      List.map_append, ← ih]
    split
    · rename_i hx
      simp [hx]
    · rename_i hx
      simp [hx]

/-- Pushing `x` `r` times appends `r` copies of `x`. -/
theorem fold_push_eq_append_replicate (x : Nat) : ∀ (r : Nat) (acc : Array Nat),
    Nat.fold r (fun _ _ acc => acc.push x) acc = acc ++ Array.replicate r x
  | 0, acc => by simp
  | r + 1, acc => by
    rw [Nat.fold_succ, fold_push_eq_append_replicate x r acc, Array.replicate_succ,
      Array.append_push]

/-- Pushing `f 0, …, f (n - 1)` into a buffer whose `push` appends to its model `toArray` appends
them to the model. -/
theorem toArray_fold_push_eq_append_ofFn {B : Type v} (toArray : B → Array α)
    (push : B → α → B) (h : ∀ b y, toArray (push b y) = (toArray b).push y) :
    ∀ (n : Nat) (f : Fin n → α) (b : B),
      toArray (Nat.fold n (fun i hi b => push b (f ⟨i, hi⟩)) b) = toArray b ++ Array.ofFn f
  | 0, f, b => by simp
  | n + 1, f, b => by
    have ih := toArray_fold_push_eq_append_ofFn toArray push h n (fun i => f i.castSucc) b
    simp only [Fin.castSucc_mk] at ih
    rw [Nat.fold_succ, h, ih, Array.ofFn_succ, Array.push_eq_append, Array.push_eq_append,
      Array.append_assoc]

/-- Pushing `x` `r` times into a buffer whose `push` appends to its model `toArray` appends `r`
copies of `x` to the model. -/
theorem toArray_fold_push_eq_append_replicate {B : Type v} (toArray : B → Array α)
    (push : B → α → B) (h : ∀ b y, toArray (push b y) = (toArray b).push y) (x : α) :
    ∀ (r : Nat) (b : B),
      toArray (Nat.fold r (fun _ _ b => push b x) b) = toArray b ++ Array.replicate r x
  | 0, b => by simp
  | r + 1, b => by
    rw [Nat.fold_succ, h, toArray_fold_push_eq_append_replicate toArray push h x r b,
      Array.replicate_succ, Array.append_push]

/-- Writing with `Array.setIfInBounds` at each step of a fold keeps the size of the array. -/
@[simp] theorem size_fold_setIfInBounds : ∀ (N : Nat) (P : (k : Nat) → k < N → Nat)
    (V : (k : Nat) → k < N → β) (xs : Array β),
    (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs).size = xs.size
  | 0, _, _, _ => by simp
  | N + 1, P, V, xs => by
    rw [Nat.fold_succ, Array.size_setIfInBounds]
    exact size_fold_setIfInBounds N (fun k hk => P k (by lia)) (fun k hk => V k (by lia)) xs

/-- In a fold that writes `V k` at position `P k` at step `k`, a position that no write reaches
keeps its entry. -/
theorem getElem_fold_setIfInBounds_of_forall_ne : ∀ (N : Nat) (P : (k : Nat) → k < N → Nat)
    (V : (k : Nat) → k < N → β) (xs : Array β) (x : Nat)
    (hx : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs).size),
    (∀ k (hk : k < N), P k hk ≠ x) →
    (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs)[x] =
      xs[x]'(by simpa using hx)
  | 0, _, _, _, _, _, _ => by simp
  | N + 1, P, V, xs, x, hx, hne => by
    have hx' : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k (by lia)) (V k (by lia)))
        xs).size := by simpa using hx
    simp only [Nat.fold_succ]
    rw [Array.getElem_setIfInBounds hx']
    simp only [hne N (by lia), ↓reduceIte]
    exact getElem_fold_setIfInBounds_of_forall_ne N (fun k hk => P k (by lia))
      (fun k hk => V k (by lia)) xs x hx' fun k hk => hne k (by lia)

/-- In a fold that writes `V k` at position `P k` at step `k`, a position keeps the last entry
written to it. -/
theorem getElem_fold_setIfInBounds_of_last : ∀ (N : Nat) (P : (k : Nat) → k < N → Nat)
    (V : (k : Nat) → k < N → β) (xs : Array β) (x : Nat)
    (hx : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs).size)
    (k : Nat) (hk : k < N), P k hk = x → (∀ k' (hk' : k' < N), k < k' → P k' hk' ≠ x) →
    (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k hk) (V k hk)) xs)[x] = V k hk
  | 0, _, _, _, _, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | N + 1, P, V, xs, x, hx, k, hk, hpk, hlast => by
    have hx' : x < (Nat.fold N (fun k hk acc => acc.setIfInBounds (P k (by lia)) (V k (by lia)))
        xs).size := by simpa using hx
    simp only [Nat.fold_succ]
    rw [Array.getElem_setIfInBounds hx']
    by_cases hkN : k = N
    · subst hkN
      simp only [hpk, ↓reduceIte]
    · have hne : P N (by lia) ≠ x := hlast N (by lia) (by lia)
      simp only [hne, ↓reduceIte]
      exact getElem_fold_setIfInBounds_of_last N (fun k hk => P k (by lia))
        (fun k hk => V k (by lia)) xs x hx' k (by lia) hpk
        fun k' hk' hkk' => hlast k' (by lia) hkk'

/-- A fold over `Q` rows of `L` entries is a fold over the `Q * L` entries, in the order of
`q * L + l`. -/
theorem fold_fold_eq_fold_mul {γ : Type v} :
    ∀ (Q L : Nat) (g : (q : Nat) → q < Q → (l : Nat) → l < L → γ → γ) (init : γ),
    Nat.fold Q (fun q hq acc => Nat.fold L (fun l hl acc => g q hq l hl acc) acc) init =
      Nat.fold (Q * L) (fun k hk acc => g (k / L) (Nat.div_lt_of_lt_mul' hk) (k % L)
        (Nat.mod_lt_of_lt_mul hk) acc) init
  | 0, L, g, init => by rw [Nat.fold_congr (Nat.zero_mul L)]; simp
  | Q + 1, L, g, init => by
    rw [Nat.fold_succ, fold_fold_eq_fold_mul Q L (fun q hq => g q (by lia)) init,
      Nat.fold_congr (Nat.succ_mul Q L), Nat.fold_add]
    congr 1
    funext l hl acc
    have e1 : (Q * L + l) / L = Q := Nat.mul_add_div_of_lt hl
    have e2 : (Q * L + l) % L = l := Nat.mul_add_mod_of_lt hl
    exact Nat.congr_arg₂_of_lt (fun q hq r hr => g q hq r hr acc) _ _ _ _ e1.symm e2.symm

/-- A map that commutes with the steps of a fold commutes with the fold. -/
theorem apply_fold_eq_fold {γ : Type v} {δ : Type w} (φ : γ → δ) : ∀ (N : Nat)
    (f : (k : Nat) → k < N → γ → γ) (f' : (k : Nat) → k < N → δ → δ),
    (∀ k hk c, φ (f k hk c) = f' k hk (φ c)) →
      ∀ init, φ (Nat.fold N f init) = Nat.fold N f' (φ init)
  | 0, _, _, _, _ => by simp
  | N + 1, f, f', h, init => by
    rw [Nat.fold_succ, Nat.fold_succ, h,
      apply_fold_eq_fold φ N (fun k hk => f k (by lia)) (fun k hk => f' k (by lia))
        (fun k hk c => h k (by lia) c)]

/-- Induction on the steps of `Nat.fold`: a property that holds at the start and is kept by each
step holds at the end. -/
theorem fold_induction {β : Type v} {n : Nat} (f : (i : Nat) → i < n → β → β) (init : β)
    (P : Nat → β → Prop) (h0 : P 0 init) (hs : ∀ i (h : i < n) x, P i x → P (i + 1) (f i h x)) :
    P n (Nat.fold n f init) := by
  suffices ∀ k (hk : k ≤ n), P k (Nat.fold k (fun i h => f i (by lia)) init) from
    this n (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.fold_succ]
    exact hs k (by lia) _ (ih (by lia))

/-- Folding `op` over the values `g i` from `xs.foldl op x` is folding `op` over `xs` with the
values `g i` pushed. -/
theorem fold_op_eq_foldl_fold_push {δ : Type x} (op : δ → α → δ) :
    ∀ (n : Nat) (g : (i : Nat) → i < n → α) (xs : Array α) (x : δ),
    Nat.fold n (fun i h acc => op acc (g i h)) (xs.foldl op x) =
      (Nat.fold n (fun i h b => b.push (g i h)) xs).foldl op x
  | 0, _, _, _ => by simp
  | n + 1, g, xs, x => by
    rw [Nat.fold_succ, Nat.fold_succ, Array.foldl_push,
      Nat.fold_op_eq_foldl_fold_push op n (fun i h => g i (by lia)) xs x]

/-- `fold_op_eq_foldl_fold_push` for two nested folds: folding `op` over the values of the rows
from `xs.foldl op x` is folding `op` over `xs` with the values of the rows pushed. -/
theorem fold_fold_op_eq_foldl_fold_fold_push {β : Type v} {δ : Type x} (op : δ → α → δ) :
    ∀ (outer inner : Nat) (row : (q : Nat) → q < outer → β) (f : β → (l : Nat) → l < inner → α)
      (xs : Array α) (x : δ),
    Nat.fold outer (fun q hq acc => Nat.fold inner (fun l hl acc => op acc (f (row q hq) l hl)) acc)
        (xs.foldl op x) =
      (Nat.fold outer (fun q hq b => Nat.fold inner (fun l hl b => b.push (f (row q hq) l hl)) b)
        xs).foldl op x
  | 0, _, _, _, _, _ => by simp
  | outer + 1, inner, row, f, xs, x => by
    rw [Nat.fold_succ, Nat.fold_succ,
      Nat.fold_fold_op_eq_foldl_fold_fold_push op outer inner (fun q hq => row q (by lia)) f xs x,
      Nat.fold_op_eq_foldl_fold_push]

end Nat

namespace Fin

/-- A fold over `Fin n` does not depend on how `n` is written. -/
theorem foldl_cast {γ : Type u} {n m : Nat} (e : n = m) (f : γ → Fin m → γ) (init : γ) :
    Fin.foldl n (fun acc k => f acc (k.cast e)) init = Fin.foldl m f init := by
  subst e; rfl

end Fin

namespace List

/-- A left fold over a list is a fold over the positions of its entries. -/
theorem foldl_eq_fin_foldl {δ β : Type u} (f : δ → β → δ) :
    ∀ (l : List β) (init : δ),
      l.foldl f init = Fin.foldl l.length (fun acc i => f acc l[(i : Nat)]) init
  | [], init => by simp
  | x :: l, init => by
    rw [List.foldl_cons, foldl_eq_fin_foldl f l]
    exact (Fin.foldl_succ (n := l.length) (fun acc i => f acc (x :: l)[(i : Nat)]) init).symm

/-- Adding the weights at each value adds to the entry `v`, in order, the weights of `v`. -/
theorem getElem_foldl_modify_add (xs : List (Nat × Float)) (v : Nat) :
    ∀ (init : Array Float) (hv : v < init.size),
      (xs.foldl (fun acc p => acc.modify p.1 (· + p.2)) init)[v]'(by
        rwa [List.size_foldl_eq_size_of_size_eq _ _ (fun _ _ => Array.size_modify ..)]) =
        ((xs.filter (·.1 == v)).map (·.2)).foldl (· + ·) init[v] := by
  induction xs with
  | nil => intro init hv; simp
  | cons u xs ih =>
    intro init hv
    simp only [List.foldl_cons]
    rw [ih _ (by simpa using hv), Array.getElem_modify, List.filter_cons]
    by_cases h : u.1 = v
    · simp [h]
    · simp [h]

/-- A left fold over `List.range n` is `Nat.fold n`. -/
theorem foldl_range_eq_fold (g : δ → Nat → δ) (n : Nat) (init : δ) :
    (List.range n).foldl g init = Nat.fold n (fun i _ acc => g acc i) init := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]; rfl

/-- A left fold over `List.ofFn x` is `Nat.fold` over the positions, reading the entries. -/
theorem foldl_ofFn_eq_fold {n : Nat} (x : Fin n → β) (g : δ → β → δ) (init : δ) :
    (List.ofFn x).foldl g init = Nat.fold n (fun i h acc => g acc (x ⟨i, h⟩)) init := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ_last, List.foldl_append, ih, Nat.fold_succ]
    rfl

end List

namespace Array

/-- `Nat.fold` over the positions of an array, reading its entries, is `Array.foldl`. -/
theorem fold_getElem_eq_foldl (xs : Array α) (f : δ → α → δ) (init : δ) :
    Nat.fold xs.size (fun i h acc => f acc xs[i]) init = xs.foldl f init := by
  rw [Nat.fold_eq_finRange_foldl, ← Array.foldl_toList]
  have h : (List.finRange xs.size).map (fun i => xs[i]) = xs.toList := by
    apply List.ext_getElem <;> simp
  rw [← h, List.foldl_map]
  congr 1

/-- `Array.foldl` is `Nat.fold` over the `n = xs.size` positions, reading the entries. -/
theorem foldl_eq_fold_of_size_eq {δ : Type w} (xs : Array α) (n : Nat) (hn : xs.size = n)
    (f : δ → α → δ) (init : δ) :
    xs.foldl f init = Nat.fold n (fun i h acc => f acc (xs[i]'(by lia))) init := by
  subst hn
  exact (Array.fold_getElem_eq_foldl xs f init).symm

/-- `Nat.fold` over the entries `1, …, n` of an array of size `n + 1` is the fold over the tail of
its list. -/
theorem fold_getElem_succ_eq_foldl_tail (xs : Array α) (n : Nat) (hn : n + 1 = xs.size)
    (f : α → α → α) (init : α) :
    Nat.fold n (fun i h acc => f acc (xs[i + 1]'(by lia))) init = xs.toList.tail.foldl f init := by
  rw [Nat.fold_eq_finRange_foldl]
  have h : (List.finRange n).map (fun i => xs[i.val + 1]'(by lia)) = xs.toList.tail := by
    apply List.ext_getElem (by
      simp only [List.length_map, List.length_finRange, List.length_tail, Array.length_toList]
      lia)
    intro i h₁ h₂
    rw [List.getElem_map, List.getElem_tail]
    simp
  rw [← h, List.foldl_map]

end Array

namespace Vector

/-- A left fold that writes `V b` at position `P b` of a vector with `Vector.set`, for each entry `b`
of a list, computes on the underlying array the same writes with `Array.setIfInBounds`. -/
theorem toArray_foldl_set {n : Nat} (P : β → Nat) (hP : ∀ b, P b < n) (V : β → α) :
    ∀ (l : List β) (xs : Vector α n),
      (l.foldl (fun xs b => xs.set (P b) (V b) (hP b)) xs).toArray =
        l.foldl (fun acc b => acc.setIfInBounds (P b) (V b)) xs.toArray
  | [], _ => rfl
  | b :: l, xs => by
    simp only [List.foldl_cons]
    rw [toArray_foldl_set P hP V l]
    simp [Array.setIfInBounds_def, hP]

end Vector
