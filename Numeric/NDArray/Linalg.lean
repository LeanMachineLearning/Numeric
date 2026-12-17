/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast
public import Numeric.Complex
public import Numeric.Spec.NDArray.Broadcast
public import Numeric.NDArray.Manipulation
public import Numeric.Spec.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Manipulation

/-!
# Linear algebra

`matmul` follows the array API standard:

* two arrays with at least two axes are stacks of matrices; their leading (batch) axes broadcast
  together and the last two axes are multiplied as matrices;
* a 1-dimensional first argument is treated as a row vector, and a 1-dimensional second argument as
  a column vector; the corresponding axis is removed from the result.

Each entry of a product is the sum `a[…, i, 0] * b[…, 0, l] + ⋯ + a[…, i, n-1] * b[…, n-1, l]`,
accumulated from `0` from left to right (`getElem_matmulCore`). NumericTheory identifies it with
`Matrix.mul` over a semiring.

## Implementation

All products (`matmul`, `tensordot`, `vecdot`) run through the kernel `Storage.matmulBuf`, which
reads the matrices of each batch at their offsets in the buffers of the factors, without
materializing the broadcast. It builds each output row with `dot4Loop`, which computes four entries
of the row at once (they share the entries of `a` they read, and their additions are independent),
and `dot1Loop` for the last `q % 4` entries. Each entry still sees the additions of its own sum in
the order of the specification. The loops count with `UInt32`: their positions then convert to `Nat`
without a test, so that the inner loop has no `Nat` arithmetic. Buffers too large for `UInt32`
positions go through `matmulRowNat`. For large products (`PackPanels`), the columns of each matrix
of `b` are first copied into panels of four columns (`packPanels`), which `dot4Loop` then reads in
order instead of by columns. Products by a single column (`q = 1`: matrix-vector products, `vecdot`
with a vector) compute four rows at a time instead (`matmulCol` and `dot4RowsLoop`).
-/

public section

universe u

namespace Numeric

open Shape

/-! ### Matrix-product kernels -/

namespace Storage

variable {α : Type u} [Storage α]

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

/-- The loop of a dot product with `UInt32` counters: for the steps `k, …, n - 1`, adds
`a[ia] * b[ib]` to the accumulator `c`, then moves `ia` by one and `ib` by `qU`. Started at `k = 0`
with `ia = ao` and `ib = bo`, it returns `c + a[ao] * b[bo] + a[ao + 1] * b[bo + q] + ⋯`, added from
the left. -/
@[specialize] def dot1Loop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32) (ao bo : Nat)
    (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, bo + k * qU.toNat < size b)
    (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c : α) : α :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ UInt32.lt_iff_toNat_lt.1 h
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    dot1Loop a b n nU qU ao bo hn hsa hsb ha hb (k + 1) (ia + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := ha _ h'
        rw [uint32_toNat_add_one (by lia), hia hk]
        lia)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [uint32_toNat_add (by rw [hib hk]; lia), hib hk]
        lia)
      (c + get a ia.toNat (by rw [hia hk]; exact ha _ hk) *
        get b ib.toNat (by rw [hib hk]; exact hb _ hk))
  else c
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [uint32_toNat_add_one (by lia)]
  lia

/-- Four dot products sharing the row of `a`: the loop of `dot1Loop` for the columns `ib`, `ib + 1`,
`ib + 2` and `ib + 3` of `b` at once, with the accumulators `c0`, …, `c3`. It appends the four
results to `out`. -/
@[specialize] def dot4Loop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32) (ao bo : Nat)
    (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b)
    (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c0 c1 c2 c3 : α) (out : Buf α) :
    Buf α :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ UInt32.lt_iff_toNat_lt.1 h
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    have hb' := hb _ hk
    let x := get a ia.toNat (by rw [hia hk]; exact ha _ hk)
    let ib' := ib.toUInt64
    dot4Loop a b n nU qU ao bo hn hsa hsb ha hb (k + 1) (ia + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := ha _ h'
        rw [uint32_toNat_add_one (by lia), hia hk]
        lia)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [uint32_toNat_add (by rw [hib hk]; lia), hib hk]
        lia)
      (c0 + x * get b ib.toNat (by rw [hib hk]; lia))
      (c1 + x * get b (ib' + 1).toNat
        (by rw [uint32_toNat_toUInt64_add _ _ (by decide), hib hk]; simp; lia))
      (c2 + x * get b (ib' + 2).toNat
        (by rw [uint32_toNat_toUInt64_add _ _ (by decide), hib hk]; simp; lia))
      (c3 + x * get b (ib' + 3).toNat
        (by rw [uint32_toNat_toUInt64_add _ _ (by decide), hib hk]; simp; lia))
      out
  else push (push (push (push out c0) c1) c2) c3
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [uint32_toNat_add_one (by lia)]
  lia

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

/-- Four dot products sharing the column of `b`: the loop of `dot1Loop` for the rows `ia`,
`ia + n`, `ia + 2 * n` and `ia + 3 * n` of `a` at once, with the accumulators `c0`, …, `c3`. It
appends the four results to `out`. -/
@[specialize] def dot4RowsLoop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32)
    (ao bo : Nat) (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + 3 * n + k < size a) (hb : ∀ k < n, bo + k * qU.toNat < size b)
    (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c0 c1 c2 c3 : α) (out : Buf α) :
    Buf α :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ UInt32.lt_iff_toNat_lt.1 h
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    have ha' := ha _ hk
    let y := get b ib.toNat (by rw [hib hk]; exact hb _ hk)
    let ia' := ia.toUInt64
    let n1 := nU.toUInt64
    dot4RowsLoop a b n nU qU ao bo hn hsa hsb ha hb (k + 1) (ia + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := ha _ h'
        rw [uint32_toNat_add_one (by lia), hia hk]
        lia)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [uint32_toNat_add (by rw [hib hk]; lia), hib hk]
        lia)
      (c0 + get a ia.toNat (by rw [hia hk]; lia) * y)
      (c1 + get a (ia' + 1 * n1).toNat
        (by rw [uint32_toNat_toUInt64_add_mul _ _ _ (by decide), hia hk, hn]; simp; lia) * y)
      (c2 + get a (ia' + 2 * n1).toNat
        (by rw [uint32_toNat_toUInt64_add_mul _ _ _ (by decide), hia hk, hn]; simp; lia) * y)
      (c3 + get a (ia' + 3 * n1).toNat
        (by rw [uint32_toNat_toUInt64_add_mul _ _ _ (by decide), hia hk, hn]; simp; lia) * y)
      out
  else push (push (push (push out c0) c1) c2) c3
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [uint32_toNat_add_one (by lia)]
  lia

/-- Copies four columns of a matrix of `b`: for the steps `k, …, n - 1`, appends `b[ib]`, …,
`b[ib + 3]` to `out`, then moves `ib` by `qU`. -/
@[specialize] def pack4Loop (b : Buf α) (n : Nat) (nU qU : UInt32) (bo : Nat) (hn : nU.toNat = n)
    (hsb : size b ≤ UInt32.size) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b) (k ib : UInt32)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (out : Buf α) : Buf α :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ UInt32.lt_iff_toNat_lt.1 h
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    have hb' := hb _ hk
    let ib' := ib.toUInt64
    pack4Loop b n nU qU bo hn hsb hb (k + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [uint32_toNat_add (by rw [hib hk]; lia), hib hk]
        lia)
      (push (push (push (push out (get b ib.toNat (by rw [hib hk]; lia)))
        (get b (ib' + 1).toNat
          (by rw [uint32_toNat_toUInt64_add _ _ (by decide), hib hk]; simp; lia)))
        (get b (ib' + 2).toNat
          (by rw [uint32_toNat_toUInt64_add _ _ (by decide), hib hk]; simp; lia)))
        (get b (ib' + 3).toNat
          (by rw [uint32_toNat_toUInt64_add _ _ (by decide), hib hk]; simp; lia)))
  else out
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [uint32_toNat_add_one (by lia)]
  lia

/-- The columns `0, …, 4 * (q / 4) - 1` of the `n × q` matrix of `b` at `bo`, as `q / 4` panels of
`n × 4` entries in row-major order: the entry `j` of the row `k` of the panel `cb` is
`b[bo + k * q + 4 * cb + j]`. `matmulRowPacked` reads the panels in order. -/
@[specialize] def packPanels (b : Buf α) (n q bo : Nat) (hn : n < UInt32.size)
    (hq : q < UInt32.size) (hsb : size b ≤ UInt32.size)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hnU : nU.toNat = n := uint32_toNat_toUInt32 hn
  have hqU : qU.toNat = q := uint32_toNat_toUInt32 hq
  ufold (q / 4) (fun cb hcb out =>
    pack4Loop b n nU qU (bo + 4 * cb) hnU hsb
      (fun k hk => by rw [hqU]; have := hb k hk (4 * cb + 3) (by lia); lia)
      0 (bo + 4 * cb).toUInt32
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * cb) (by lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (Nat.lt_of_lt_of_le h0 hsb)) out)
    (empty (q / 4 * (n * 4)))

/-- The sizes for which the matrix-product kernels count with `UInt32`. -/
@[expose] def MatmulSmall (a b : Buf α) (n q : Nat) : Prop :=
  n < UInt32.size ∧ q < UInt32.size ∧ size a ≤ UInt32.size ∧ size b ≤ UInt32.size

instance (a b : Buf α) (n q : Nat) : Decidable (MatmulSmall a b n q) := by
  unfold MatmulSmall; exact inferInstance

theorem add_mul_lt {X Y m i : Nat} (hX : X < Y) (hi : i < m) : X * m + i < Y * m := by
  have : (X + 1) * m ≤ Y * m := Nat.mul_le_mul_right _ hX
  rw [Nat.succ_mul] at this
  lia

theorem lt_uint32_of_lt {m s : Nat} (h : m < s) (hs : s ≤ UInt32.size) : m < UInt32.size :=
  Nat.lt_of_lt_of_le h hs

/-- Appends to `out` the row of `q` entries whose entry `l` is
`Fin.foldl n (fun acc k => acc + a[ao + k] * b[bo + k * q + l]) 0`: four entries at a time with
`dot4Loop`, then the remaining ones with `dot1Loop`. -/
@[specialize] def matmulRow [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ k < n, ao + k < size a)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) (out : Buf α) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hn : nU.toNat = n := uint32_toNat_toUInt32 hs.1
  have hq : qU.toNat = q := uint32_toNat_toUInt32 hs.2.1
  let out := ufold (q / 4) (fun cb hcb out =>
    dot4Loop a b n nU qU ao (bo + 4 * cb) hn hs.2.2.1 hs.2.2.2 ha
      (fun k hk => by rw [hq]; have := hb k hk (4 * cb + 3) (by lia); lia)
      0 ao.toUInt32 (bo + 4 * cb).toUInt32
      (fun h' => by
        have h0 := ha 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * cb) (by lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.2))
      0 0 0 0 out) out
  ufold (q % 4) (fun c hc out =>
    push out (dot1Loop a b n nU qU ao (bo + 4 * (q / 4) + c) hn hs.2.2.1 hs.2.2.2 ha
      (fun k hk => by
        rw [hq]
        have := hb k hk (4 * (q / 4) + c) (by have := Nat.div_add_mod q 4; lia)
        lia)
      0 ao.toUInt32 (bo + 4 * (q / 4) + c).toUInt32
      (fun h' => by
        have h0 := ha 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * (q / 4) + c)
          (by have := Nat.div_add_mod q 4; lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero, ← Nat.add_assoc] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.2))
      0)) out

/-- Appends to `out` the same row as `matmulRow`, reading the columns `0, …, 4 * (q / 4) - 1` of `b`
in the panels `pk` of `packPanels` (`hpk`), which `dot4Loop` reads in order. -/
@[specialize] def matmulRowPacked [Add α] [Mul α] [Zero α] (a b pk : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (hpk : size pk = q / 4 * (n * 4)) (hpks : size pk ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (out : Buf α) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hn : nU.toNat = n := uint32_toNat_toUInt32 hs.1
  have hq : qU.toNat = q := uint32_toNat_toUInt32 hs.2.1
  let out := ufold (q / 4) (fun cb hcb out =>
    dot4Loop a pk n nU 4 ao (cb * (n * 4)) hn hs.2.2.1 hpks ha
      (fun k hk => by
        rw [hpk, UInt32.toNat_ofNat]
        have := add_mul_lt (m := n * 4) hcb (show k * 4 + 3 < n * 4 by lia)
        lia)
      0 ao.toUInt32 (cb * (n * 4)).toUInt32
      (fun h' => by
        have h0 := ha 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.1))
      (fun h' => by
        have := add_mul_lt (m := n * 4) hcb (show 0 * 4 + 3 < n * 4 by simp at h'; lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero]
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt (s := size pk) (by rw [hpk]; lia) hpks))
      0 0 0 0 out) out
  ufold (q % 4) (fun c hc out =>
    push out (dot1Loop a b n nU qU ao (bo + 4 * (q / 4) + c) hn hs.2.2.1 hs.2.2.2 ha
      (fun k hk => by
        rw [hq]
        have := hb k hk (4 * (q / 4) + c) (by have := Nat.div_add_mod q 4; lia)
        lia)
      0 ao.toUInt32 (bo + 4 * (q / 4) + c).toUInt32
      (fun h' => by
        have h0 := ha 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * (q / 4) + c)
          (by have := Nat.div_add_mod q 4; lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero, ← Nat.add_assoc] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.2))
      0)) out

/-- Appends to `out` the column `0` of a product of the `p × n` matrix of `a` at `ao` by the matrix
of `b` at `bo`: the entry `i` is `Fin.foldl n (fun acc k => acc + a[ao + i * n + k] * b[bo + k * q]) 0`.
It computes four rows at a time with `dot4RowsLoop`, then the remaining ones with `dot1Loop`: the
kernel of products by a single column (`q = 1`), whose entries are the column. -/
@[specialize] def matmulCol [Add α] [Mul α] [Zero α] (a b : Buf α) (p n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ i < p, ∀ k < n, ao + i * n + k < size a)
    (hb : ∀ k < n, bo + k * q < size b) (out : Buf α) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hn : nU.toNat = n := uint32_toNat_toUInt32 hs.1
  have hq : qU.toNat = q := uint32_toNat_toUInt32 hs.2.1
  let out := ufold (p / 4) (fun rb hrb out =>
    dot4RowsLoop a b n nU qU (ao + 4 * rb * n) bo hn hs.2.2.1 hs.2.2.2
      (fun k hk => by
        have := ha (4 * rb + 3) (by lia) k hk
        rw [Nat.add_mul] at this
        lia)
      (fun k hk => by rw [hq]; exact hb k hk)
      0 (ao + 4 * rb * n).toUInt32 bo.toUInt32
      (fun h' => by
        have h0 := ha (4 * rb) (by lia) 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.2))
      0 0 0 0 out) out
  ufold (p % 4) (fun r hr out =>
    push out (dot1Loop a b n nU qU (ao + (4 * (p / 4) + r) * n) bo hn hs.2.2.1 hs.2.2.2
      (fun k hk => ha _ (by have := Nat.div_add_mod p 4; lia) k hk)
      (fun k hk => by rw [hq]; exact hb k hk)
      0 (ao + (4 * (p / 4) + r) * n).toUInt32 bo.toUInt32
      (fun h' => by
        have h0 := ha (4 * (p / 4) + r) (by have := Nat.div_add_mod p 4; lia) 0
          (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact uint32_toNat_toUInt32 (lt_uint32_of_lt h0 hs.2.2.2))
      0)) out

/-- Appends to `out` the same row as `matmulRow`, computed entry by entry with `Nat` positions: the
kernel for buffers too large for `UInt32` counters. -/
@[specialize] def matmulRowNat [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (out : Buf α) : Buf α :=
  ufold q (fun l hl out => push out (Fin.foldl n (fun acc k =>
    acc + get a (ao + k) (ha k k.isLt) * get b (bo + k * q + l) (hb k k.isLt l hl)) 0)) out

/-- The offsets `o.1` of a `p × n` matrix in `a` and `o.2` of an `n × q` matrix in `b`, both stored
in row-major order, fit in the buffers. -/
@[expose] def MatmulFits (a b : Buf α) (p n q : Nat) (o : Nat × Nat) : Prop :=
  (∀ i < p, ∀ k < n, o.1 + i * n + k < size a) ∧ ∀ k < n, ∀ l < q, o.2 + k * q + l < size b

theorem size_push (b : Buf α) (x : α) : size (push b x) = size b + 1 := by
  simp [size_eq]

/-- The size of a fold whose every step adds `w` entries. -/
theorem size_fold_add {m w : Nat} (step : (i : Nat) → i < m → Buf α → Buf α)
    (hstep : ∀ i hi out, size (step i hi out) = size out + w) (init : Buf α) :
    size (Nat.fold m step init) = size init + m * w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.fold_succ, hstep, ih (fun i hi => step i (by lia)) (fun i hi out => hstep i _ out),
      Nat.succ_mul, Nat.add_assoc]

/-- The products for which `matmulBuf` packs the columns of `b` into panels with `packPanels`: when
the `n × q` matrices of `b` are too large for the first cache levels, so that reading them by
columns would be slow, and each panel serves enough rows (`p`) to repay the copy. -/
@[expose] def PackPanels (p n q : Nat) : Prop :=
  64 ≤ p ∧ q / 4 * (n * 4) ≤ UInt32.size ∧ 16384 ≤ n * q

instance (p n q : Nat) : Decidable (PackPanels p n q) := by
  unfold PackPanels; exact inferInstance

theorem size_pack4Loop (b : Buf α) (n : Nat) (nU qU : UInt32) (bo : Nat) (hn : nU.toNat = n)
    (hsb : size b ≤ UInt32.size) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b) :
    ∀ (m : Nat) (k ib : UInt32) (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat)
      (out : Buf α) (_ : k.toNat + m = n),
      size (pack4Loop b n nU qU bo hn hsb hb k ib hib out) = size out + m * 4
  | 0, k, ib, hib, out, hm => by
    rw [pack4Loop]
    have h : ¬ k < nU := by rw [UInt32.lt_iff_toNat_lt, hn]; lia
    simp [h]
  | m + 1, k, ib, hib, out, hm => by
    rw [pack4Loop]
    have h : k < nU := by rw [UInt32.lt_iff_toNat_lt]; lia
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      uint32_toNat_add_one (by have := nU.toNat_lt_size; lia)
    simp only [h, ↓reduceDIte]
    rw [size_pack4Loop b n nU qU bo hn hsb hb m (k + 1) _ _ _ (by rw [hk1]; lia)]
    simp only [size_push]
    lia

theorem size_packPanels (b : Buf α) (n q bo : Nat) (hn : n < UInt32.size)
    (hq : q < UInt32.size) (hsb : size b ≤ UInt32.size)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) :
    size (packPanels b n q bo hn hq hsb hb) = q / 4 * (n * 4) := by
  unfold packPanels
  simp only [ufold_eq_fold]
  rw [size_fold_add (w := n * 4) _ (fun _ _ out => by
    rw [size_pack4Loop b n _ _ _ _ hsb _ n _ _ _ out (by simp), Nat.mul_comm n 4])]
  simp [size_eq]

/-- The entries, in row-major order, of `nb` products of a `p × n` matrix of `a` by an `n × q`
matrix of `b`: the matrices of the product `β` are at the offsets `offs β` in the buffers. The entry
`l` of the row `i` of the product `β` is `Fin.foldl n (fun acc k => acc + a[i, k] * b[k, l]) 0`.
The offsets are computed once per product. Each product is computed by `matmulCol` if `q = 1`, and
otherwise row by row with `matmulRowPacked` (after packing the matrix of `b`) for large products,
`matmulRow` for the others, or `matmulRowNat` if the buffers are too large for `UInt32`
positions. -/
@[specialize] def matmulBuf [Add α] [Mul α] [Zero α] (a b : Buf α) (nb p n q : Nat)
    (offs : (β : Nat) → β < nb → Nat × Nat) (h : ∀ β hβ, MatmulFits a b p n q (offs β hβ)) :
    Buf α :=
  if hs : MatmulSmall a b n q then
    if hq1 : q = 1 then
      ufold nb (fun β hβ out =>
        let o := offs β hβ
        matmulCol a b p n q o.1 o.2 hs (h β hβ).1 (fun k hk => (h β hβ).2 k hk 0 (by lia)) out)
        (empty (nb * (p * q)))
    else if hpk : PackPanels p n q then
      ufold nb (fun β hβ out =>
        let o := offs β hβ
        let pk := packPanels b n q o.2 hs.1 hs.2.1 hs.2.2.2 (h β hβ).2
        have hpk' : size pk = q / 4 * (n * 4) := size_packPanels ..
        ufold p (fun i hi out =>
          matmulRowPacked a b pk n q (o.1 + i * n) o.2 hs hpk' (hpk' ▸ hpk.2.1)
            (fun k hk => (h β hβ).1 i hi k hk) (h β hβ).2 out) out)
        (empty (nb * (p * q)))
    else
      ufold nb (fun β hβ out =>
        let o := offs β hβ
        ufold p (fun i hi out =>
          matmulRow a b n q (o.1 + i * n) o.2 hs
            (fun k hk => (h β hβ).1 i hi k hk) (h β hβ).2 out) out)
        (empty (nb * (p * q)))
  else
    ufold nb (fun β hβ out =>
      let o := offs β hβ
      ufold p (fun i hi out =>
        matmulRowNat a b n q (o.1 + i * n) o.2
          (fun k hk => (h β hβ).1 i hi k hk) (h β hβ).2 out) out)
      (empty (nb * (p * q)))

theorem size_dot4Loop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32) (ao bo : Nat)
    (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b)
    (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c0 c1 c2 c3 : α) (out : Buf α) :
    size (dot4Loop a b n nU qU ao bo hn hsa hsb ha hb k ia ib hia hib c0 c1 c2 c3 out) =
      size out + 4 := by
  fun_induction dot4Loop <;> simp_all [size_push]

theorem size_matmulRow [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ k < n, ao + k < size a)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) (out : Buf α) :
    size (matmulRow a b n q ao bo hs ha hb out) = size out + q := by
  unfold matmulRow
  simp only [ufold_eq_fold]
  rw [size_fold_add (w := 1) _ (fun _ _ _ => size_push _ _),
    size_fold_add (w := 4) _ (fun _ _ _ => size_dot4Loop ..)]
  have := Nat.div_add_mod q 4
  lia

theorem size_matmulRowPacked [Add α] [Mul α] [Zero α] (a b pk : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (hpk : size pk = q / 4 * (n * 4)) (hpks : size pk ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (out : Buf α) :
    size (matmulRowPacked a b pk n q ao bo hs hpk hpks ha hb out) = size out + q := by
  unfold matmulRowPacked
  simp only [ufold_eq_fold]
  rw [size_fold_add (w := 1) _ (fun _ _ _ => size_push _ _),
    size_fold_add (w := 4) _ (fun _ _ _ => size_dot4Loop ..)]
  have := Nat.div_add_mod q 4
  lia

theorem size_dot4RowsLoop [Add α] [Mul α] (a b : Buf α) (n : Nat) (nU qU : UInt32) (ao bo : Nat)
    (hn : nU.toNat = n) (hsa : size a ≤ UInt32.size) (hsb : size b ≤ UInt32.size)
    (ha : ∀ k < n, ao + 3 * n + k < size a) (hb : ∀ k < n, bo + k * qU.toNat < size b)
    (k ia ib : UInt32) (hia : k.toNat < n → ia.toNat = ao + k.toNat)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (c0 c1 c2 c3 : α) (out : Buf α) :
    size (dot4RowsLoop a b n nU qU ao bo hn hsa hsb ha hb k ia ib hia hib c0 c1 c2 c3 out) =
      size out + 4 := by
  fun_induction dot4RowsLoop <;> simp_all [size_push]

theorem size_matmulCol [Add α] [Mul α] [Zero α] (a b : Buf α) (p n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ i < p, ∀ k < n, ao + i * n + k < size a)
    (hb : ∀ k < n, bo + k * q < size b) (out : Buf α) :
    size (matmulCol a b p n q ao bo hs ha hb out) = size out + p := by
  unfold matmulCol
  simp only [ufold_eq_fold]
  rw [size_fold_add (w := 1) _ (fun _ _ _ => size_push _ _),
    size_fold_add (w := 4) _ (fun _ _ _ => size_dot4RowsLoop ..)]
  have := Nat.div_add_mod p 4
  lia

theorem size_matmulRowNat [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (out : Buf α) : size (matmulRowNat a b n q ao bo ha hb out) = size out + q := by
  unfold matmulRowNat
  simp only [ufold_eq_fold]
  rw [size_fold_add (w := 1) _ (fun _ _ _ => size_push _ _), Nat.mul_one]

theorem size_matmulBuf [Add α] [Mul α] [Zero α] (a b : Buf α) (nb p n q : Nat)
    (offs : (β : Nat) → β < nb → Nat × Nat) (h : ∀ β hβ, MatmulFits a b p n q (offs β hβ)) :
    size (matmulBuf a b nb p n q offs h) = nb * (p * q) := by
  unfold matmulBuf
  split
  · split
    · rename_i hq1
      simp only [ufold_eq_fold]
      rw [size_fold_add (w := p * q) _ (fun _ _ _ => by rw [size_matmulCol, hq1, Nat.mul_one])]
      simp [size_eq]
    split
    · simp only [ufold_eq_fold]
      rw [size_fold_add (w := p * q) _ (fun _ _ _ => by
        rw [size_fold_add (w := q) _ (fun _ _ _ => size_matmulRowPacked ..)])]
      simp [size_eq]
    · simp only [ufold_eq_fold]
      rw [size_fold_add (w := p * q) _ (fun _ _ _ => by
        rw [size_fold_add (w := q) _ (fun _ _ _ => size_matmulRow ..)])]
      simp [size_eq]
  · simp only [ufold_eq_fold]
    rw [size_fold_add (w := p * q) _ (fun _ _ _ => by
      rw [size_fold_add (w := q) _ (fun _ _ _ => size_matmulRowNat ..)])]
    simp [size_eq]

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- The multi-index of the first factor of a batched matrix product, for the output multi-index
`J`: batch coordinates broadcast to the batch shape `A`, row `i`, column `k`. -/
@[expose] def matmulLeftIndex (A batch : Shape) (J : List Nat) (k : Nat) : List Nat :=
  broadcastIndex A (J.take batch.length) ++ [(J.drop batch.length).getD 0 0, k]

/-- The multi-index of the second factor of a batched matrix product, for the output multi-index
`J`: batch coordinates broadcast to the batch shape `B`, row `k`, column `l`. -/
@[expose] def matmulRightIndex (B batch : Shape) (J : List Nat) (k : Nat) : List Nat :=
  broadcastIndex B (J.take batch.length) ++ [k, (J.drop batch.length).getD 1 0]

/-- The position, in a stack of matrices of batch shape `A`, of the matrix used by the batch `β` of
the broadcast batch shape `batch` (both in row-major order). -/
@[expose] def batchPos (A batch : Shape) (β : Nat) : Nat :=
  flatIndex A (broadcastIndex A (unflattenIndex batch β))

theorem batchPos_lt {A batch : Shape} (h : BroadcastsTo A batch) {β : Nat} (hβ : β < batch.size) :
    batchPos A batch β < A.size :=
  flatIndex_lt (inBounds_broadcastIndex h (inBounds_unflattenIndex hβ))

/-- `batchPos A batch β`, computed without lists when `A` is `batch` (`same`) or holds a single
matrix (`single`), as `batchPosFast_eq` states. -/
@[expose] def batchPosFast (same single : Bool) (A batch : Shape) (β : Nat) : Nat :=
  if same then β else if single then 0 else batchPos A batch β

theorem batchPosFast_eq {A batch : Shape} (h : BroadcastsTo A batch) {β : Nat}
    (hβ : β < batch.size) :
    batchPosFast (A == batch) (A.size == 1) A batch β = batchPos A batch β := by
  unfold batchPosFast
  split
  · rename_i hs
    simp only [beq_iff_eq] at hs
    subst hs
    unfold batchPos
    rw [broadcastIndex_self (inBounds_unflattenIndex hβ), flatIndex_unflattenIndex hβ]
  · split
    · rename_i hs
      have := batchPos_lt h hβ
      simp only [beq_iff_eq] at hs
      lia
    · rfl

/-- The offsets of the matrices of the batch `β` in the buffers of the factors of `matmulCore`
fit. -/
theorem matmulFits_batchPos (a b : NDArray α) {A B batch : Shape} {p n q : Nat}
    (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) {β : Nat} (hβ : β < batch.size) :
    Storage.MatmulFits a.buf b.buf p n q
      (batchPos A batch β * (p * n), batchPos B batch β * (n * q)) := by
  have hA := batchPos_lt (broadcastsTo_of_broadcastShapes hbatch).1 hβ
  have hB := batchPos_lt (broadcastsTo_of_broadcastShapes hbatch).2 hβ
  refine ⟨fun i hi k hk => ?_, fun k hk l hl => ?_⟩
  · rw [a.size_buf, ha, size_append, Nat.add_assoc]
    simpa using Storage.add_mul_lt hA (Storage.add_mul_lt hi hk)
  · rw [b.size_buf, hb, size_append, Nat.add_assoc]
    simpa using Storage.add_mul_lt hB (Storage.add_mul_lt hk hl)

/-- The product of two stacks of matrices: `a` of shape `A ++ [p, n]` and `b` of shape
`B ++ [n, q]`, whose batch shapes `A` and `B` broadcast to `batch`. The kernel `Storage.matmulBuf`
reads the matrices of each batch in the buffers of `a` and `b`, without materializing the
broadcast. -/
@[specialize] def matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) : NDArray α :=
  let sameA := A == batch
  let singleA := A.size == 1
  let sameB := B == batch
  let singleB := B.size == 1
  { shape := batch ++ [p, q]
    buf := Storage.matmulBuf a.buf b.buf batch.size p n q
      (fun β _ => (batchPosFast sameA singleA A batch β * (p * n),
        batchPosFast sameB singleB B batch β * (n * q)))
      (fun β hβ => by
        rw [batchPosFast_eq (broadcastsTo_of_broadcastShapes hbatch).1 hβ,
          batchPosFast_eq (broadcastsTo_of_broadcastShapes hbatch).2 hβ]
        exact matmulFits_batchPos a b ha hb hbatch hβ)
    size_buf := by
      rw [Storage.size_matmulBuf, size_append]
      simp }

@[simp] theorem shape_matmulCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (A B batch : Shape)
    (p n q : Nat) (ha : a.shape = A ++ [p, n]) (hb : b.shape = B ++ [n, q])
    (hbatch : broadcastShapes A B = some batch) :
    (matmulCore a b A B batch p n q ha hb hbatch).shape = batch ++ [p, q] := by rfl

/-- Splits a shape with at least two axes into its batch shape and its last two axes. -/
@[expose] def splitLast2? : Shape → Option (Shape × Nat × Nat)
  | [p, n] => some ([], p, n)
  | x :: y :: z :: rest => (splitLast2? (y :: z :: rest)).map fun (A, p, n) => (x :: A, p, n)
  | _ => none

theorem eq_of_splitLast2? : {s A : Shape} → {p n : Nat} → splitLast2? s = some (A, p, n) →
    s = A ++ [p, n]
  | [_, _], _, _, _, h => by simp [splitLast2?] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | x :: y :: z :: rest, A, p, n, h => by
    simp only [splitLast2?, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨A', p', n', h', hA⟩ := h
    simp only [Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl, rfl⟩ := hA
    rw [eq_of_splitLast2? h']
    rfl
  | [], _, _, _, h => by simp [splitLast2?] at h
  | [_], _, _, _, h => by simp [splitLast2?] at h

/-- `matmul` of two arrays with at least two axes each, or `none` if the shapes do not fit. -/
def matmulND? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  match ha : splitLast2? a.shape, hb : splitLast2? b.shape with
  | some (A, p, n), some (B, n', q) =>
    if hn : n' = n then
      match hbatch : broadcastShapes A B with
      | some batch =>
        some (matmulCore a b A B batch p n q (eq_of_splitLast2? ha) (hn ▸ eq_of_splitLast2? hb) hbatch)
      | none => none
    else none
  | _, _ => none

/-- The array API's `matmul`, or `none` if the shapes do not fit. A 1-dimensional first argument is
a row vector and a 1-dimensional second argument is a column vector; the corresponding axis is then
removed from the result. -/
def matmul? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  match a.shape, b.shape with
  | [n], [n'] => do
    let c ← matmulND? (← a.reshape? [1, (n : Int)]) (← b.reshape? [(n' : Int), 1])
    c.reshape? []
  | [n], _ => do
    let c ← matmulND? (← a.reshape? [1, (n : Int)]) b
    c.reshape? ((c.shape.eraseIdx (c.ndim - 2)).map Int.ofNat)
  | _, [n'] => do
    let c ← matmulND? a (← b.reshape? [(n' : Int), 1])
    c.reshape? (c.shape.dropLast.map Int.ofNat)
  | _, _ => matmulND? a b

/-- The array API's `matmul`. Panics if the shapes do not fit. -/
def matmul [Add α] [Mul α] [Zero α] (a b : NDArray α) : NDArray α :=
  match a.matmul? b with
  | some c => c
  | none => panic! s!"matmul: shapes {a.shape} and {b.shape} do not fit"

/-- The shape of the free axes of the first factor of `tensordot`. -/
@[expose] def tdFree1 (a : NDArray α) (n : Nat) : Shape := a.shape.take (a.ndim - n)

/-- The contracted shape of `tensordot`. -/
@[expose] def tdContracted (b : NDArray α) (n : Nat) : Shape := b.shape.take n

/-- The shape of the free axes of the second factor of `tensordot`. -/
@[expose] def tdFree2 (b : NDArray α) (n : Nat) : Shape := b.shape.drop n

theorem tdShape_left (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    a.shape = tdFree1 a n ++ tdContracted b n := by
  rw [tdFree1, tdContracted, ← h, List.take_append_drop]

theorem tdShape_right (b : NDArray α) (n : Nat) : b.shape = tdContracted b n ++ tdFree2 b n :=
  (List.take_append_drop n b.shape).symm

/-- The first factor of `tensordot`, as a matrix: free coordinates by contracted coordinates. -/
def tdLeft (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    NDArray α :=
  a.reshape [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)]
    (by rw [tdShape_left a b n h, size_append]; simp)

/-- The second factor of `tensordot`, as a matrix: contracted coordinates by free coordinates. -/
def tdRight (b : NDArray α) (n : Nat) : NDArray α :=
  b.reshape [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)]
    (by rw [tdShape_right b n, size_append]; simp)

theorem shape_tdLeft (a b : NDArray α) (n : Nat) (h : a.shape.drop (a.ndim - n) = b.shape.take n) :
    (tdLeft a b n h).shape = [] ++ [Shape.size (tdFree1 a n), Shape.size (tdContracted b n)] := by rfl

theorem shape_tdRight (b : NDArray α) (n : Nat) :
    (tdRight b n).shape = [] ++ [Shape.size (tdContracted b n), Shape.size (tdFree2 b n)] := by rfl

/-- `tensordot` when the contracted axes fit: a matrix product of the reshaped factors. -/
def tensordotCore [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat)
    (h : a.shape.drop (a.ndim - n) = b.shape.take n) : NDArray α :=
  (matmulCore (tdLeft a b n h) (tdRight b n) [] [] [] _ _ _ (shape_tdLeft a b n h)
    (shape_tdRight b n) (broadcastShapes_self [])).reshape (tdFree1 a n ++ tdFree2 b n)
    (by rw [shape_matmulCore, size_append]; simp)

/-- `tensordot a b n`: contracts the last `n` axes of `a` with the first `n` axes of `b`, which must
have the same lengths. The entry at `i ++ j` (free coordinates of `a`, then of `b`) is the sum of
`a[i ++ k] * b[k ++ j]` over the contracted multi-indices `k`, in row-major order, accumulated from
`0` (`getElem_tensordot`). It runs as a matrix product. Returns `none` if the axes do not fit. -/
def tensordot? [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat) : Option (NDArray α) :=
  if h : a.shape.drop (a.ndim - n) = b.shape.take n then
    some (tensordotCore a b n h)
  else none

/-- The array API's `tensordot` with an integer `axes`. Panics if the axes do not fit. -/
def tensordot [Add α] [Mul α] [Zero α] (a b : NDArray α) (n : Nat := 2) : NDArray α :=
  match a.tensordot? b n with
  | some c => c
  | none => panic! s!"tensordot: shapes {a.shape} and {b.shape} do not fit for {n} axes"

/-! ### `tensordot` with lists of axes -/

/-- The axes among `0, …, n - 1` that are not in `axes`, in increasing order: the free axes of a
factor of `tensordot`. -/
@[expose] def freeAxes (n : Nat) (axes : List Nat) : List Nat := (List.range n).filter (· ∉ axes)

/-- The contracted axes of a factor of `tensordot` with `ndim` axes, given as in NumPy, possibly
negative: `none` if an axis is out of range or if two of them are the same axis. -/
@[expose] def tdAxes? (ndim : Nat) (axes : List Int) : Option (List Nat) :=
  match axes.mapM (normalizeAxis ndim) with
  | some ax => if ax.Nodup then some ax else none
  | none => none

/-- `a.permuteDims? p`, without copying `a` when `p` is the identity. -/
def permuteDimsCopy? (a : NDArray α) (p : List Nat) : Option (NDArray α) :=
  if p = List.range a.ndim then some a else a.permuteDims? p

/-- NumPy's `tensordot(a, b, axes=(axesA, axesB))`: contracts the axes `axesA` of `a` with the axes
`axesB` of `b`, pairwise, which must have the same lengths. The axes may be negative, counted from
the end. The result has the free axes of `a`, then those of `b`, in their order. Its entry at
`i ++ j` is the sum of the products `a[…] * b[…]` over the multi-indices `k` of the contracted axes,
taken in the order of `axesA` (and `axesB`), in row-major order, accumulated from `0`
(`getElem_tensordotAxes?`).

As NumPy, it moves the contracted axes of `a` to the end and those of `b` to the front
(`permuteDims`, skipped when the axes are already in place), then multiplies the matrices of the
reshaped arrays (`tensordot?`, `matmulCore`). Returns `none`, where NumPy raises, if `axesA` and
`axesB` have different lengths, if an axis is out of range, if an axis appears twice in a list (also
as a negative and a nonnegative axis), or if the lengths of paired axes differ. -/
def tensordotAxes? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    Option (NDArray α) :=
  match tdAxes? a.ndim axesA, tdAxes? b.ndim axesB with
  | some ax, some bx =>
    if ax.length = bx.length then
      match a.permuteDimsCopy? (freeAxes a.ndim ax ++ ax),
        b.permuteDimsCopy? (bx ++ freeAxes b.ndim bx) with
      | some a', some b' => a'.tensordot? b' ax.length
      | _, _ => none
    else none
  | _, _ => none

/-- NumPy's `tensordot` with lists of axes, as `tensordotAxes?`. Panics if the axes do not fit. -/
def tensordotAxes! [Add α] [Mul α] [Zero α] (a b : NDArray α) (axesA axesB : List Int) :
    NDArray α :=
  match a.tensordotAxes? b axesA axesB with
  | some c => c
  | none => panic! s!"tensordot: axes {axesA} and {axesB} do not fit the shapes {a.shape} and {b.shape}"

/-- Moves the axis `k` of `a` to the end, as `moveaxis?`, without copying `a` when `k` is already
its last axis. -/
def moveaxisLast? (a : NDArray α) (k : Nat) : Option (NDArray α) :=
  if k + 1 = a.ndim then some a else a.moveaxis? k (a.ndim - 1)

/-- The conjugates of the entries of `a`, as NumPy's `conj`: `a` itself on a real type. -/
def conjugate [Conjugate α] (a : NDArray α) : NDArray α :=
  if Conjugate.isReal α then a else a.mapSame Conjugate.conj

/-- `vecdot` without the conjugation: the sum of the products of the entries of `a` and `b` along
`axis` (the last one by default), whose lengths must agree, the other axes broadcasting together.
It runs as a batched matrix product of rows by columns. -/
def vecdotCore? [Add α] [Mul α] [Zero α] (a b : NDArray α) (axis : Int := -1) :
    Option (NDArray α) :=
  match normalizeAxis a.ndim axis, normalizeAxis b.ndim axis with
  | some ka, some kb =>
    -- Move the contracted axis to the end, as a row of `a` and a column of `b`.
    match a.moveaxisLast? ka, b.moveaxisLast? kb with
    | some a', some b' =>
      if b'.ndim = 1 then
        -- A single vector `b`: the product of the matrix of the rows of `a` by the column `b`.
        let rows : Shape := a'.shape.dropLast
        match a'.reshape? [(rows.size : Int), (a'.shape.getLastD 0 : Int)],
          b'.reshape? [(b'.shape.getLastD 0 : Int), 1] with
        | some a'', some b'' =>
          match a''.matmulND? b'' with
          | some c => c.reshape? (rows.map Int.ofNat)
          | none => none
        | _, _ => none
      else
      -- Insert the axes of length one by reshaping, which does not copy the entries.
      match a'.reshape? ((a'.shape.insertIdx (a'.ndim - 1) 1).map Int.ofNat),
        b'.reshape? ((b'.shape ++ [1]).map Int.ofNat) with
      | some a'', some b'' =>
        match a''.matmulND? b'' with
        -- Remove the two axes of length one of the product.
        | some c => c.reshape? ((c.shape.take (c.ndim - 2)).map Int.ofNat)
        | none => none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-- The array API's `vecdot`, as NumPy's: the sum of the products of the conjugates of the entries
of `a` with the entries of `b` along `axis` (the last one by default), whose lengths must agree, the
other axes broadcasting together. On real entries the conjugation does nothing. -/
def vecdot? [Add α] [Mul α] [Zero α] [Conjugate α] (a b : NDArray α) (axis : Int := -1) :
    Option (NDArray α) :=
  vecdotCore? a.conjugate b axis

end NDArray

end Numeric
