/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Init

/-!
# Natural numbers and machine integers

Arithmetic facts about `Nat`, `Int`, `UInt32` and `UInt64`: bounds on quotients, remainders and
products, used for index computations.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core and the other files of `Numeric/ForLean`. They keep the names
they had in Numeric's other files.
-/

@[expose] public section

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}


namespace Numeric

/-- A block of `len` entries starting at `p * S + o`, in a buffer of at least `P * S` entries, with
`p < P` and `o + len ≤ S`, is inside the buffer. -/
theorem slab_bound {P S p o len n : Nat} (hS : P * S ≤ n) (hp : p < P) (ho : o + len ≤ S) :
    p * S + o + len ≤ n := by
  have h := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hp)
  rw [Nat.succ_mul] at h
  generalize p * S = x at *
  generalize P * S = y at *
  lia

theorem gatherAxis_off_bound {x n B : Nat} (hx : x < n) : x * B + B ≤ n * B := by
  have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hx)
  rwa [Nat.succ_mul] at this

end Numeric

namespace Numeric.NDArray

theorem takeAlongSame_bound {P N B p x b : Nat} (hp : p < P) (hx : x < N) (hb : b < B) :
    p * (N * B) + x * B + b < P * (N * B) := by
  have h1 := gatherAxis_off_bound (B := B) hx
  have h2 := slab_bound (o := x * B + b) (len := 1) (Nat.le_refl (P * (N * B))) hp (by lia)
  lia

theorem takeAlongBuf_ind_lt {P M B p i b : Nat} (hp : p < P) (hi : i < M) (hb : b < B) :
    (p * M + i) * B + b < P * (M * B) := by
  have := takeAlongSame_bound (N := M) hp hi hb
  rw [Nat.add_mul, Nat.mul_assoc]
  lia

end Numeric.NDArray

namespace Numeric

theorem div_of_mul_add {q K r : Nat} (hr : r < K) : (q * K + r) / K = q := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by lia), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem mod_of_mul_add {q K r : Nat} (hr : r < K) : (q * K + r) % K = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

end Numeric

namespace Numeric.Storage

theorem dep_congr {β : Type u} {n K : Nat} (A : (q : Nat) → q < n → (r : Nat) → r < K → β)
    {q q' r r' : Nat} (hq : q < n) (hq' : q' < n) (hr : r < K) (hr' : r' < K) (h₁ : q = q')
    (h₂ : r = r') : A q hq r hr = A q' hq' r' hr' := by
  subst h₁ h₂; rfl

end Numeric.Storage

namespace Numeric

theorem mul_add_lt {x X y n : Nat} (hx : x < X) (hy : y < n) : x * n + y < X * n :=
  calc x * n + y < x * n + n := by lia
    _ = (x + 1) * n := (Nat.succ_mul x n).symm
    _ ≤ X * n := Nat.mul_le_mul_right _ hx

theorem roll_lt {i n : Nat} (t : Int) (h : i < n) : (((i : Int) - t) % (n : Int)).toNat < n := by
  have hn : (0 : Int) < n := by lia
  have h1 := Int.emod_nonneg ((i : Int) - t) (Int.ne_of_gt hn)
  have h2 := Int.emod_lt_of_pos ((i : Int) - t) hn
  lia

end Numeric

namespace Numeric.Storage

theorem uint32_toNat_add {x y : UInt32} (h : x.toNat + y.toNat < UInt32.size) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

theorem uint32_toNat_add_one {x : UInt32} (h : x.toNat + 1 < UInt32.size) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [uint32_toNat_add (by rw [UInt32.toNat_one]; exact h), UInt32.toNat_one]

theorem uint32_toNat_toUInt64_add (x : UInt32) (c : UInt64) (hc : c.toNat < UInt32.size) :
    (x.toUInt64 + c).toNat = x.toNat + c.toNat := by
  have := x.toNat_lt_size
  rw [UInt64.toNat_add, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt]
  simp only [UInt32.size] at *
  lia

theorem uint32_toNat_toUInt32 {m : Nat} (h : m < UInt32.size) : m.toUInt32.toNat = m :=
  UInt32.toNat_ofNat_of_lt' h

theorem uint32_toNat_toUInt64_add_mul (x y : UInt32) (c : UInt64) (hc : c.toNat ≤ 3) :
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

theorem add_mul_lt {X Y m i : Nat} (hX : X < Y) (hi : i < m) : X * m + i < Y * m := by
  have : (X + 1) * m ≤ Y * m := Nat.mul_le_mul_right _ hX
  rw [Nat.succ_mul] at this
  lia

theorem lt_uint32_of_lt {m s : Nat} (h : m < s) (hs : s ≤ UInt32.size) : m < UInt32.size :=
  Nat.lt_of_lt_of_le h hs

end Numeric.Storage

namespace Numeric

theorem lt_mul_of_lt_of_lt {o outer inner i : Nat} (ho : o < outer) (hi : i < inner) :
    o * inner + i < outer * inner := by
  have : (o + 1) * inner ≤ outer * inner := Nat.mul_le_mul_right _ ho
  rw [Nat.succ_mul] at this
  lia

theorem mul_add_le_mul_of_lt {o outer k : Nat} (ho : o < outer) : o * k + k ≤ outer * k := by
  have : (o + 1) * k ≤ outer * k := Nat.mul_le_mul_right _ ho
  rwa [Nat.succ_mul] at this

theorem mul_add_le_mul_of_lt_of_le {o outer n r cnt : Nat} (ho : o < outer) (hr : r + cnt ≤ n) :
    o * n + r + cnt ≤ outer * n := by
  have := mul_add_le_mul_of_lt (k := n) ho
  lia

/-- The position of entry `i` of slice `r` of block `o`, in a buffer of `outer` blocks of `n`
slices of `inner` entries, is in the buffer. -/
theorem block_pos_lt {o outer n r inner i : Nat} (ho : o < outer) (hr : r < n) (hi : i < inner) :
    (o * n + r) * inner + i < outer * n * inner :=
  lt_mul_of_lt_of_lt (lt_mul_of_lt_of_lt ho hr) hi

theorem block_row_le {o outer n r inner : Nat} (ho : o < outer) (hr : r < n) :
    (o * n + r) * inner + inner ≤ outer * n * inner :=
  mul_add_le_mul_of_lt (lt_mul_of_lt_of_lt (i := r) ho hr)

end Numeric

namespace Numeric.Storage

theorem toNat_add_one_of_lt {x : USize} (h : x.toNat + 1 < USize.size) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt h]

theorem toNat_add_of_lt {x y : USize} (h : x.toNat + y.toNat < USize.size) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [USize.toNat_add, Nat.mod_eq_of_lt h]

theorem sortSeg_bounds2 {lo n s sz m p : Nat} (hmn : m < n) (hn : lo + n ≤ s) (hsn : s + m ≤ sz)
    (hp1 : lo ≤ p) (hp2 : p ≤ lo + m) :
    lo + m ≤ sz ∧ s + (lo + m - p) ≤ sz ∧ lo + n ≤ sz ∧ p + (s + (lo + m - p) - s) = lo + m ∧
      s ≤ s + (lo + m - p) ∧ lo + m ≤ lo + n ∧ lo + m < sz ∧ lo ≤ lo + m := by
  lia

theorem sortSeg_halves {n : Nat} (h4 : 4 ≤ n) :
    2 ≤ (n + 1) / 2 ∧ 2 ≤ n - (n + 1) / 2 ∧ (n + 1) / 2 < n ∧ n - (n + 1) / 2 < n ∧
      ((n + 1) / 2 + 1) / 2 ≤ (n + 1) / 2 ∧ (n - (n + 1) / 2 + 1) / 2 ≤ (n + 1) / 2 := by
  lia

theorem sortSeg_bounds {lo n s sz m : Nat} (hmn : m ≤ n) (hn : lo + n ≤ s) (hsn : s + m ≤ sz) :
    lo + m ≤ s ∧ lo + m + (n - m) ≤ s ∧ s + m ≤ sz ∧ lo + n ≤ sz ∧ lo + (s + m - s) = lo + m ∧
      s ≤ s + m ∧ lo + m ≤ lo + n ∧ s + (lo + m - lo) ≤ sz ∧ lo + m ≤ sz := by
  lia

theorem sortLanes_bounds {outer L inner N : Nat} (hN : N = outer * L * inner) :
    outer * inner * L ≤ N ∧ N + (L + 1) / 2 ≤ N + (L + 1) / 2 ∧
      outer * inner * L ≤ N + (L + 1) / 2 := by
  subst hN
  have : outer * inner * L = outer * L * inner := Nat.mul_right_comm _ _ _
  lia

end Numeric.Storage

namespace Numeric

theorem scan_bound {o outer L inner x len : Nat} (ho : o < outer) (h : x + len ≤ L) :
    (o * L + x) * inner + len * inner ≤ outer * L * inner := by
  rw [← Nat.add_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right inner (show o * L + x + len ≤ o * L + L by lia))
  exact Nat.mul_le_mul_right inner (mul_add_le_mul_of_lt ho)

/-- The positions read by `diffStep` are in the buffer: the entry `m` of the slab `o` of the result
reads the positions `o * (L * B) + m` and `o * (L * B) + B + m` of the input. -/
theorem diff_bound {P L B o m : Nat} (ho : o < P) (hm : m < (L - 1) * B) :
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

end Numeric

namespace Numeric.UnpackedFloat

/-- The lexicographic comparison of exponents and mantissas, as a disjunction. -/
theorem isLE_lex {e₁ e₂ : Int} {m₁ m₂ : Nat} :
    ((compare e₁ e₂).then (compare m₁ m₂)).isLE ↔ e₁ < e₂ ∨ (e₁ = e₂ ∧ m₁ ≤ m₂) := by
  rw [Ordering.isLE_then_iff_or, Int.compare_eq_lt, Int.compare_eq_eq, Nat.isLE_compare]

/-- Swapping a lexicographic comparison of exponents and mantissas swaps its arguments. -/
theorem swap_lex {e₁ e₂ : Int} {m₁ m₂ : Nat} :
    ((compare e₁ e₂).then (compare m₁ m₂)).swap = (compare e₂ e₁).then (compare m₂ m₁) := by
  rw [Ordering.swap_then, Int.compare_swap, Nat.compare_swap]

end Numeric.UnpackedFloat

namespace Numeric.NDArray

theorem concat_entry_lt {P p S x B b n : Nat} (hp : p < P) (hn : P * (n * B) ≤ S) (hx : x < n)
    (hb : b < B) : p * (n * B) + (x * B + b) < S := by
  have h1 := gatherAxis_off_bound (B := B) hx
  have h2 := slab_bound (o := x * B + b) (len := 1) hn hp (by lia)
  lia

end Numeric.NDArray

namespace Numeric.Storage

theorem add_lt_of_add_three_lt {x s : Nat} (j : Nat) (hj : j ≤ 3) (h : x + 3 < s) : x + j < s := by
  lia

theorem row_lt_of_lt {s ao n k : Nat} (ha : ∀ k < n, ao + 3 * n + k < s) {r : Nat} (hr : r ≤ 3)
    (hk : k < n) : ao + r * n + k < s := by
  have := ha k hk
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n hr
  lia

theorem div_lt_of_lt_mul' {k outer inner : Nat} (h : k < outer * inner) : k / inner < outer := by
  have : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact (Nat.div_lt_iff_lt_mul this).2 h

theorem mod_lt_of_lt_mul' {k outer inner : Nat} (h : k < outer * inner) : k % inner < inner := by
  have : 0 < inner := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact Nat.mod_lt _ this

theorem block_pos_lt' {q outer n inner r : Nat} (hq : q < outer * inner) (hr : r < n) :
    (q / inner * n + r) * inner + q % inner < outer * n * inner :=
  block_pos_lt (div_lt_of_lt_mul' hq) hr (mod_lt_of_lt_mul' hq)

theorem mem_block_iff {x o inner : Nat} (hi : 0 < inner) :
    (o * inner ≤ x ∧ x < o * inner + inner) ↔ x / inner = o := by
  rw [Nat.div_eq_iff hi]
  generalize o * inner = y
  lia

theorem sub_eq_mod_of_div_eq {x o inner : Nat} (h : x / inner = o) : x - o * inner = x % inner := by
  rw [Nat.mod_eq_sub_mul_div, h, Nat.mul_comm]

theorem div_mod_lane {inner q r : Nat} (hr : r < inner) :
    (q * inner + r) / inner = q ∧ (q * inner + r) % inner = r := by
  have hI : 0 < inner := by lia
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hI, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem lane_bound {outer L inner q r : Nat} (hq : q < outer) (hr : r < inner) :
    (q * inner + r) * L + L ≤ outer * inner * L ∧ q * inner + r < outer * inner := by
  have h1 : q * inner + r < outer * inner := by
    have := Nat.mul_le_mul_right inner (Nat.succ_le_of_lt hq); rw [Nat.succ_mul] at this; lia
  refine ⟨?_, h1⟩
  have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h1); rw [Nat.succ_mul] at this; lia

theorem div_lt_of_lt_mul3 {q outer L inner : Nat} (hq : q < outer * L * inner) :
    q / inner / L < outer :=
  div_lt_of_lt_mul' (div_lt_of_lt_mul' hq)

theorem mod_lt_of_lt_mul3 {q outer L inner : Nat} (hq : q < outer * L * inner) :
    q / inner % L < L :=
  mod_lt_of_lt_mul' (div_lt_of_lt_mul' hq)

theorem div_mod_block {o L t inner i : Nat} (ht : t < L) (hi : i < inner) :
    ((o * L + t) * inner + i) / inner = o * L + t ∧ ((o * L + t) * inner + i) % inner = i ∧
      (o * L + t) / L = o ∧ (o * L + t) % L = t := by
  have hinner : 0 < inner := by lia
  have hL : 0 < L := by lia
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hinner, Nat.div_eq_of_lt hi, Nat.add_zero]
  · rw [Nat.mul_add_mod_of_lt hi]
  · rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt ht, Nat.add_zero]
  · rw [Nat.mul_add_mod_of_lt ht]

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

end Numeric.Storage
