/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Nat
public import Numeric.Storage
public import Numeric.Properties.Storage

/-!
# Matrix-product kernels

The kernel of all products (`NDArray.matmul`, `tensordot`, `vecdot`): `Storage.matmulBuf` computes
the products of `nb` pairs of matrices stored in two buffers at given offsets, each entry
`Fin.foldl n (fun acc k => acc + a[i, k] * b[k, l]) 0`. It builds each output row with `dot4Loop`,
which computes four entries of the row at once (they share the entries of `a` they read, and their
additions are independent), and `dot1Loop` for the last `q % 4` entries. Each entry still sees the
additions of its own sum in the order of the specification. The loops count with `UInt32`: their
positions then convert to `Nat` without a test, so that the inner loop has no `Nat` arithmetic.
Buffers too large for `UInt32` positions go through `matmulRowNat`. For large products
(`PackPanels`), the columns of each matrix of `b` are first copied into panels of four columns
(`packPanels`), which `dot4Loop` then reads in order instead of by columns. Products by a single
column (`q = 1`: matrix-vector products, `vecdot` with a vector) compute four rows at a time instead
(`matmulCol` and `dot4RowsLoop`).

Their properties are in `Numeric.Properties.Storage.Matmul`.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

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
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    dot1Loop a b n nU qU ao bo hn hsa hsb ha hb (k + 1) (ia + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := ha _ h'
        rw [UInt32.toNat_add_one_of_lt (by lia), hia hk]
        lia)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [UInt32.toNat_add_of_lt (by rw [hib hk]; lia), hib hk]
        lia)
      (c + get a ia.toNat (by rw [hia hk]; exact ha _ hk) *
        get b ib.toNat (by rw [hib hk]; exact hb _ hk))
  else c
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [UInt32.toNat_add_one_of_lt (by lia)]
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
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    have hb' := hb _ hk
    let x := get a ia.toNat (by rw [hia hk]; exact ha _ hk)
    let ib' := ib.toUInt64
    dot4Loop a b n nU qU ao bo hn hsa hsb ha hb (k + 1) (ia + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := ha _ h'
        rw [UInt32.toNat_add_one_of_lt (by lia), hia hk]
        lia)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [UInt32.toNat_add_of_lt (by rw [hib hk]; lia), hib hk]
        lia)
      (c0 + x * get b ib.toNat (by rw [hib hk]; lia))
      (c1 + x * get b (ib' + 1).toNat
        (by rw [UInt32.toNat_toUInt64_add_of_lt _ _ (by decide), hib hk]; simp; lia))
      (c2 + x * get b (ib' + 2).toNat
        (by rw [UInt32.toNat_toUInt64_add_of_lt _ _ (by decide), hib hk]; simp; lia))
      (c3 + x * get b (ib' + 3).toNat
        (by rw [UInt32.toNat_toUInt64_add_of_lt _ _ (by decide), hib hk]; simp; lia))
      out
  else push (push (push (push out c0) c1) c2) c3
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [UInt32.toNat_add_one_of_lt (by lia)]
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
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    have ha' := ha _ hk
    let y := get b ib.toNat (by rw [hib hk]; exact hb _ hk)
    let ia' := ia.toUInt64
    let n1 := nU.toUInt64
    dot4RowsLoop a b n nU qU ao bo hn hsa hsb ha hb (k + 1) (ia + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := ha _ h'
        rw [UInt32.toNat_add_one_of_lt (by lia), hia hk]
        lia)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [UInt32.toNat_add_of_lt (by rw [hib hk]; lia), hib hk]
        lia)
      (c0 + get a ia.toNat (by rw [hia hk]; lia) * y)
      (c1 + get a (ia' + 1 * n1).toNat
        (by rw [UInt32.toNat_toUInt64_add_mul_of_le _ _ _ (by decide), hia hk, hn]; simp; lia) * y)
      (c2 + get a (ia' + 2 * n1).toNat
        (by rw [UInt32.toNat_toUInt64_add_mul_of_le _ _ _ (by decide), hia hk, hn]; simp; lia) * y)
      (c3 + get a (ia' + 3 * n1).toNat
        (by rw [UInt32.toNat_toUInt64_add_mul_of_le _ _ _ (by decide), hia hk, hn]; simp; lia) * y)
      out
  else push (push (push (push out c0) c1) c2) c3
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [UInt32.toNat_add_one_of_lt (by lia)]
  lia

/-- Copies four columns of a matrix of `b`: for the steps `k, …, n - 1`, appends `b[ib]`, …,
`b[ib + 3]` to `out`, then moves `ib` by `qU`. -/
@[specialize] def pack4Loop (b : Buf α) (n : Nat) (nU qU : UInt32) (bo : Nat) (hn : nU.toNat = n)
    (hsb : size b ≤ UInt32.size) (hb : ∀ k < n, bo + k * qU.toNat + 3 < size b) (k ib : UInt32)
    (hib : k.toNat < n → ib.toNat = bo + k.toNat * qU.toNat) (out : Buf α) : Buf α :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ UInt32.lt_iff_toNat_lt.1 h
    have hk1 : (k + 1).toNat = k.toNat + 1 :=
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
    have hb' := hb _ hk
    let ib' := ib.toUInt64
    pack4Loop b n nU qU bo hn hsb hb (k + 1) (ib + qU)
      (fun h' => by
        rw [hk1] at h' ⊢
        have := hb _ h'
        rw [Nat.succ_mul] at this ⊢
        rw [UInt32.toNat_add_of_lt (by rw [hib hk]; lia), hib hk]
        lia)
      (push (push (push (push out (get b ib.toNat (by rw [hib hk]; lia)))
        (get b (ib' + 1).toNat
          (by rw [UInt32.toNat_toUInt64_add_of_lt _ _ (by decide), hib hk]; simp; lia)))
        (get b (ib' + 2).toNat
          (by rw [UInt32.toNat_toUInt64_add_of_lt _ _ (by decide), hib hk]; simp; lia)))
        (get b (ib' + 3).toNat
          (by rw [UInt32.toNat_toUInt64_add_of_lt _ _ (by decide), hib hk]; simp; lia)))
  else out
termination_by n - k.toNat
decreasing_by
  have := nU.toNat_lt_size
  rw [UInt32.toNat_add_one_of_lt (by lia)]
  lia

/-- The columns `0, …, 4 * (q / 4) - 1` of the `n × q` matrix of `b` at `bo`, as `q / 4` panels of
`n × 4` entries in row-major order: the entry `j` of the row `k` of the panel `cb` is
`b[bo + k * q + 4 * cb + j]`. `matmulRowPacked` reads the panels in order. -/
@[specialize] def packPanels (b : Buf α) (n q bo : Nat) (hn : n < UInt32.size)
    (hq : q < UInt32.size) (hsb : size b ≤ UInt32.size)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hnU : nU.toNat = n := UInt32.toNat_ofNat_of_lt' hn
  have hqU : qU.toNat = q := UInt32.toNat_ofNat_of_lt' hq
  ufold (q / 4) (fun cb hcb out =>
    pack4Loop b n nU qU (bo + 4 * cb) hnU hsb
      (fun k hk => by rw [hqU]; have := hb k hk (4 * cb + 3) (by lia); lia)
      0 (bo + 4 * cb).toUInt32
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * cb) (by lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hsb)) out)
    (empty (q / 4 * (n * 4)))

/-- The sizes for which the matrix-product kernels count with `UInt32`. -/
@[expose] def MatmulSmall (a b : Buf α) (n q : Nat) : Prop :=
  n < UInt32.size ∧ q < UInt32.size ∧ size a ≤ UInt32.size ∧ size b ≤ UInt32.size

instance (a b : Buf α) (n q : Nat) : Decidable (MatmulSmall a b n q) := by
  unfold MatmulSmall; exact inferInstance

/-- Appends to `out` the row of `q` entries whose entry `l` is
`Fin.foldl n (fun acc k => acc + a[ao + k] * b[bo + k * q + l]) 0`: four entries at a time with
`dot4Loop`, then the remaining ones with `dot1Loop`. -/
@[specialize] def matmulRow [Add α] [Mul α] [Zero α] (a b : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (ha : ∀ k < n, ao + k < size a)
    (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b) (out : Buf α) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hn : nU.toNat = n := UInt32.toNat_ofNat_of_lt' hs.1
  have hq : qU.toNat = q := UInt32.toNat_ofNat_of_lt' hs.2.1
  let out := ufold (q / 4) (fun cb hcb out =>
    dot4Loop a b n nU qU ao (bo + 4 * cb) hn hs.2.2.1 hs.2.2.2 ha
      (fun k hk => by rw [hq]; have := hb k hk (4 * cb + 3) (by lia); lia)
      0 ao.toUInt32 (bo + 4 * cb).toUInt32
      (fun h' => by
        have h0 := ha 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * cb) (by lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.2))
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
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * (q / 4) + c)
          (by have := Nat.div_add_mod q 4; lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero, ← Nat.add_assoc] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.2))
      0)) out

/-- Appends to `out` the same row as `matmulRow`, reading the columns `0, …, 4 * (q / 4) - 1` of `b`
in the panels `pk` of `packPanels` (`hpk`), which `dot4Loop` reads in order. -/
@[specialize] def matmulRowPacked [Add α] [Mul α] [Zero α] (a b pk : Buf α) (n q ao bo : Nat)
    (hs : MatmulSmall a b n q) (hpk : size pk = q / 4 * (n * 4)) (hpks : size pk ≤ UInt32.size)
    (ha : ∀ k < n, ao + k < size a) (hb : ∀ k < n, ∀ l < q, bo + k * q + l < size b)
    (out : Buf α) : Buf α :=
  let nU := n.toUInt32
  let qU := q.toUInt32
  have hn : nU.toNat = n := UInt32.toNat_ofNat_of_lt' hs.1
  have hq : qU.toNat = q := UInt32.toNat_ofNat_of_lt' hs.2.1
  let out := ufold (q / 4) (fun cb hcb out =>
    dot4Loop a pk n nU 4 ao (cb * (n * 4)) hn hs.2.2.1 hpks ha
      (fun k hk => by
        rw [hpk, UInt32.toNat_ofNat]
        have := Nat.mul_add_lt_mul_of_lt_of_lt' (n := n * 4) hcb (show k * 4 + 3 < n * 4 by lia)
        lia)
      0 ao.toUInt32 (cb * (n * 4)).toUInt32
      (fun h' => by
        have h0 := ha 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.add_zero] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.1))
      (fun h' => by
        have := Nat.mul_add_lt_mul_of_lt_of_lt' (n := n * 4) hcb (show 0 * 4 + 3 < n * 4 by simp at h'; lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero]
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (m := size pk) (by rw [hpk]; lia) hpks))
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
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h') (4 * (q / 4) + c)
          (by have := Nat.div_add_mod q 4; lia)
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero, ← Nat.add_assoc] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.2))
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
  have hn : nU.toNat = n := UInt32.toNat_ofNat_of_lt' hs.1
  have hq : qU.toNat = q := UInt32.toNat_ofNat_of_lt' hs.2.1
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
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.2))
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
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.1))
      (fun h' => by
        have h0 := hb 0 (by simpa using h')
        simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero] at h0 ⊢
        exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le h0 hs.2.2.2))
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
      UInt32.toNat_add_one_of_lt (by have := nU.toNat_lt_size; lia)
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

end Numeric
