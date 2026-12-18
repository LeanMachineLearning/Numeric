/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Init

/-!
# Natural numbers and machine integers

Arithmetic facts about `Nat`, `Int`, `UInt32` and `USize`: bounds on quotients, remainders and
products, used for index computations. Most of them bound the positions of nested blocks: in a
buffer of `m * n * k` entries, made of `m` blocks of `n` rows of `k` entries, the entry `z` of the
row `y` of the block `x` is at `(x * n + y) * k + z`.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core. They are named in core's namespaces (`Nat`, `Int`, `UInt32`,
`USize`), as candidates for Lean core.
-/

@[expose] public section

universe u

namespace Nat

/-- The position `y` of the block `x`, in blocks of `n` entries, is below the end of `m` blocks
when `x < m` and `y < n`. Mathlib's `Nat.mul_add_lt_mul_of_lt_of_lt` is this with `n * x`. -/
theorem mul_add_lt_mul_of_lt_of_lt' {x y m n : Nat} (hx : x < m) (hy : y < n) :
    x * n + y < m * n := by
  have : (x + 1) * n ≤ m * n := Nat.mul_le_mul_right _ hx
  rw [Nat.succ_mul] at this
  lia

/-- The block `x` of `n` entries ends before the end of `m` blocks when `x < m`. -/
theorem mul_add_le_mul_of_lt {x m n : Nat} (hx : x < m) : x * n + n ≤ m * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hx)
  rwa [Nat.succ_mul] at this

/-- A run of `len` entries starting at `p * S + o`, in a buffer of at least `P * S` entries, with
`p < P` and `o + len ≤ S`, is inside the buffer. -/
theorem mul_add_add_le_of_mul_le {P S p o len n : Nat} (hS : P * S ≤ n) (hp : p < P)
    (ho : o + len ≤ S) : p * S + o + len ≤ n := by
  have h := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at h
  generalize p * S = x at *
  generalize P * S = y at *
  lia

/-- A run of `cnt` entries starting at the position `r` of the block `o`, in blocks of `n` entries,
ends before the end of `outer` blocks when `o < outer` and `r + cnt ≤ n`. -/
theorem mul_add_add_le_mul_of_lt_of_add_le {o outer n r cnt : Nat} (ho : o < outer)
    (hr : r + cnt ≤ n) : o * n + r + cnt ≤ outer * n := by
  have := mul_add_le_mul_of_lt (n := n) ho
  lia

/-- The entry `b` of the row `x` of the block `p`, in blocks of `N` rows of `B` entries, is below
the end of `P` blocks. -/
theorem mul_mul_add_mul_add_lt_mul_mul {P N B p x b : Nat} (hp : p < P) (hx : x < N)
    (hb : b < B) : p * (N * B) + x * B + b < P * (N * B) := by
  have h1 := mul_add_le_mul_of_lt (n := B) hx
  have h2 := mul_add_add_le_of_mul_le (o := x * B + b) (len := 1) (Nat.le_refl (P * (N * B))) hp
    (by lia)
  lia

/-- `mul_mul_add_mul_add_lt_mul_mul` in the form `(p * M + i) * B + b < P * (M * B)`. -/
theorem mul_add_mul_add_lt_mul_mul' {P M B p i b : Nat} (hp : p < P) (hi : i < M) (hb : b < B) :
    (p * M + i) * B + b < P * (M * B) := by
  have := mul_mul_add_mul_add_lt_mul_mul (N := M) hp hi hb
  rw [Nat.add_mul, Nat.mul_assoc]
  lia

/-- The entry `b` of the row `x` of the block `p`, in blocks of `n` rows of `B` entries, is in a
buffer of at least `P * (n * B)` entries when `p < P`. -/
theorem mul_mul_add_mul_add_lt_of_mul_mul_le {P p S x B b n : Nat} (hp : p < P)
    (hn : P * (n * B) ≤ S) (hx : x < n) (hb : b < B) : p * (n * B) + (x * B + b) < S := by
  have h1 := mul_add_le_mul_of_lt (n := B) hx
  have h2 := mul_add_add_le_of_mul_le (o := x * B + b) (len := 1) hn hp (by lia)
  lia

/-- The quotient of the position `c` of the block `a`, in blocks of `b` entries, by `b` is `a`: the
quotient counterpart of core's `Nat.mul_add_mod_of_lt`. -/
theorem mul_add_div_of_lt {a b c : Nat} (h : c < b) : (a * b + c) / b = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt h, Nat.zero_add]

/-- A function of two bounded numbers takes equal values at equal arguments, whatever the proofs
of the bounds. -/
theorem congr_arg₂_of_lt {β : Type u} {n K : Nat} (A : (q : Nat) → q < n → (r : Nat) → r < K → β)
    {q q' r r' : Nat} (hq : q < n) (hq' : q' < n) (hr : r < K) (hr' : r' < K) (h₁ : q = q')
    (h₂ : r = r') : A q hq r hr = A q' hq' r' hr' := by
  subst h₁ h₂; rfl

/-- The entry `i` of the row `r` of the block `o`, in a buffer of `outer` blocks of `n` rows of
`inner` entries, is in the buffer. -/
theorem mul_add_mul_add_lt_mul_mul {o outer n r inner i : Nat} (ho : o < outer) (hr : r < n)
    (hi : i < inner) : (o * n + r) * inner + i < outer * n * inner :=
  mul_add_lt_mul_of_lt_of_lt' (mul_add_lt_mul_of_lt_of_lt' ho hr) hi

/-- The row `r` of the block `o`, in a buffer of `outer` blocks of `n` rows of `inner` entries,
ends before the end of the buffer. -/
theorem mul_add_mul_add_le_mul_mul {o outer n r inner : Nat} (ho : o < outer) (hr : r < n) :
    (o * n + r) * inner + inner ≤ outer * n * inner :=
  mul_add_le_mul_of_lt (mul_add_lt_mul_of_lt_of_lt' ho hr)

/-- The rows `x, …, x + len - 1` of the block `o`, in a buffer of `outer` blocks of `L` rows of
`inner` entries, end before the end of the buffer when `x + len ≤ L`. -/
theorem mul_add_mul_add_mul_le_mul_mul {o outer L inner x len : Nat} (ho : o < outer)
    (h : x + len ≤ L) : (o * L + x) * inner + len * inner ≤ outer * L * inner := by
  rw [← Nat.add_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right inner (show o * L + x + len ≤ o * L + L by lia))
  exact Nat.mul_le_mul_right inner (mul_add_le_mul_of_lt ho)

/-- The entry `B + m` of the block `o`, in a buffer of `P` blocks of `L * B` entries, is in the
buffer when `o < P` and `m < (L - 1) * B`. -/
theorem mul_mul_add_add_lt_mul_mul {P L B o m : Nat} (ho : o < P) (hm : m < (L - 1) * B) :
    o * (L * B) + B + m < P * (L * B) := by
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hm
    · exact h
  have h1 : (L - 1) * B + B = L * B := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
  have h2 : o * (L * B) + L * B ≤ P * (L * B) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ho
  lia

/-- A bound on `x + 3` bounds `x + j` for `j ≤ 3`. -/
theorem add_lt_of_add_three_lt {x s : Nat} (j : Nat) (hj : j ≤ 3) (h : x + 3 < s) : x + j < s := by
  lia

/-- A bound on the entries `ao + 3 * n + k`, `k < n`, bounds the entries `ao + r * n + k` for
`r ≤ 3`. -/
theorem add_mul_add_lt_of_add_three_mul_add_lt {s ao n k : Nat}
    (ha : ∀ k < n, ao + 3 * n + k < s) {r : Nat} (hr : r ≤ 3) (hk : k < n) :
    ao + r * n + k < s := by
  have := ha k hk
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n hr
  lia

/-- `m / k < n` when `m < n * k`: core's `Nat.div_lt_of_lt_mul` with the factors exchanged. -/
theorem div_lt_of_lt_mul' {m n k : Nat} (h : m < n * k) : m / k < n := by
  have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact (Nat.div_lt_iff_lt_mul this).2 h

/-- `m % k < k` when `m < n * k`, which forces `0 < k`. -/
theorem mod_lt_of_lt_mul {m n k : Nat} (h : m < n * k) : m % k < k := by
  have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact Nat.mod_lt _ this

/-- The entry `q % inner` of the row `r` of the block `q / inner`, in a buffer of `outer` blocks of
`n` rows of `inner` entries, is in the buffer when `q < outer * inner`. -/
theorem div_mul_add_mul_add_mod_lt_mul_mul {q outer n inner r : Nat} (hq : q < outer * inner)
    (hr : r < n) : (q / inner * n + r) * inner + q % inner < outer * n * inner :=
  mul_add_mul_add_lt_mul_mul (div_lt_of_lt_mul' hq) hr (mod_lt_of_lt_mul hq)

/-- The positions of the block `o` of `inner` entries are those whose quotient by `inner` is `o`. -/
theorem mul_le_and_lt_mul_add_iff_div_eq {x o inner : Nat} (hi : 0 < inner) :
    (o * inner ≤ x ∧ x < o * inner + inner) ↔ x / inner = o := by
  rw [Nat.div_eq_iff hi]
  generalize o * inner = y
  lia

/-- The position of `x` in its block of `inner` entries, the block `o`, is its remainder by
`inner`. -/
theorem sub_mul_eq_mod_of_div_eq {x o inner : Nat} (h : x / inner = o) :
    x - o * inner = x % inner := by
  rw [Nat.mod_eq_sub_mul_div, h, Nat.mul_comm]

/-- The block of the position `q < outer * L * inner`, in blocks of `L` rows of `inner` entries, is
below `outer`. -/
theorem div_div_lt_of_lt_mul_mul {q outer L inner : Nat} (hq : q < outer * L * inner) :
    q / inner / L < outer :=
  div_lt_of_lt_mul' (div_lt_of_lt_mul' hq)

/-- The row of the position `q < outer * L * inner` in its block, in blocks of `L` rows of `inner`
entries, is below `L`. -/
theorem div_mod_lt_of_lt_mul_mul {q outer L inner : Nat} (hq : q < outer * L * inner) :
    q / inner % L < L :=
  mod_lt_of_lt_mul (div_lt_of_lt_mul' hq)

/-- The pieces of `L` entries of a list of `n` entries start before its end: the piece `r` exists
when `r < ⌈n / L⌉`. -/
theorem mul_lt_of_lt_div_add_sub {r n L : Nat} (h : r < (n + L - 1) / L) : r * L < n := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp at h
  · have := (Nat.le_div_iff_mul_le hL).1 (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    generalize r * L = x at *
    lia

/-- `Nat.all n p` holds exactly when `p i` holds for every `i < n`. -/
theorem all_eq_true_iff_forall (n : Nat) (p : (i : Nat) → i < n → Bool) :
    Nat.all n p = true ↔ ∀ i (h : i < n), p i h = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.all_succ, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨H, hn⟩ i hi
      by_cases e : i = n
      · subst e; exact hn
      · exact H i (by lia)
    · intro H
      exact ⟨fun i hi => H i _, H n _⟩

end Nat

namespace Int

/-- The remainder of an integer by a positive `n`, as a natural number, is below `n`. -/
theorem toNat_sub_emod_lt {i n : Nat} (t : Int) (h : i < n) :
    (((i : Int) - t) % (n : Int)).toNat < n := by
  have hn : (0 : Int) < n := by lia
  have h1 := Int.emod_nonneg ((i : Int) - t) (Int.ne_of_gt hn)
  have h2 := Int.emod_lt_of_pos ((i : Int) - t) hn
  lia

end Int

namespace UInt32

/-- Adding two `UInt32` adds their values when the sum is below `UInt32.size`. -/
theorem toNat_add_of_lt {x y : UInt32} (h : x.toNat + y.toNat < UInt32.size) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

/-- Adding one to a `UInt32` adds one to its value when the sum is below `UInt32.size`. -/
theorem toNat_add_one_of_lt {x : UInt32} (h : x.toNat + 1 < UInt32.size) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [toNat_add_of_lt (by rw [UInt32.toNat_one]; exact h), UInt32.toNat_one]

/-- Adding a `UInt64` below `UInt32.size` to a `UInt32` converted to `UInt64` adds their values. -/
theorem toNat_toUInt64_add_of_lt (x : UInt32) (c : UInt64) (hc : c.toNat < UInt32.size) :
    (x.toUInt64 + c).toNat = x.toNat + c.toNat := by
  have := x.toNat_lt_size
  rw [UInt64.toNat_add, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt]
  simp only [UInt32.size] at *
  lia

/-- `x + c * y` in `UInt64`, for `UInt32` values `x` and `y` and `c ≤ 3`, does not overflow. -/
theorem toNat_toUInt64_add_mul_of_le (x y : UInt32) (c : UInt64) (hc : c.toNat ≤ 3) :
    (x.toUInt64 + c * y.toUInt64).toNat = x.toNat + c.toNat * y.toNat := by
  have hx := x.toNat_lt_size
  have hy := y.toNat_lt_size
  have hcy : c.toNat * y.toNat ≤ 3 * y.toNat := Nat.mul_le_mul_right _ hc
  have hm : (c * y.toUInt64).toNat = c.toNat * y.toNat := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt]
    simp only [UInt32.size] at *
    lia
  rw [UInt64.toNat_add, UInt32.toNat_toUInt64, hm, Nat.mod_eq_of_lt]
  simp only [UInt32.size] at *
  lia

end UInt32

namespace USize

/-- Adding one to a `USize` adds one to its value when the sum is below `USize.size`. -/
theorem toNat_add_one_of_lt {x : USize} (h : x.toNat + 1 < USize.size) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt h]

/-- Adding two `USize` adds their values when the sum is below `USize.size`. -/
theorem toNat_add_of_lt {x y : USize} (h : x.toNat + y.toNat < USize.size) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

/-- Adding two `USize` adds their values when the sum is at most a number below `USize.size`. -/
theorem toNat_add_of_le {x y : USize} {N : Nat} (h : x.toNat + y.toNat ≤ N) (hN : N < USize.size) :
    (x + y).toNat = x.toNat + y.toNat :=
  toNat_add_of_lt (by lia)

/-- A numeral below `2 ^ 32` is a `USize` with the same value. -/
theorem toNat_ofNat_of_lt_two_pow {k : Nat} (h : k < 2 ^ 32) : (OfNat.ofNat k : USize).toNat = k := by
  show (USize.ofNat k).toNat = k
  rw [USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h USize.le_size)]

/-- Adding a numeral to a `USize` adds it to its value when the sum is below `USize.size`. -/
theorem toNat_add_ofNat_of_lt {x : USize} {k : Nat} (h : x.toNat + k < USize.size) :
    (x + OfNat.ofNat k).toNat = x.toNat + k := by
  have hk : (OfNat.ofNat k : USize).toNat = k := by
    show (USize.ofNat k).toNat = k
    rw [USize.toNat_ofNat_of_lt' (by lia)]
  rw [USize.toNat_add, hk, Nat.mod_eq_of_lt h]

end USize
