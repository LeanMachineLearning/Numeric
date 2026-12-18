/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.NDArray.Basic
public import Numeric.Storage.All

/-!
# The code of `bincount`

The twins of the specifications `bincount?` and `bincountWeights?` of `Numeric.NDArray.Histogram`,
which the `@[csimp]` theorems there substitute in compiled code. Instead of lists of entries, they
read the buffer of `x` three times: whether every value is non-negative (`binsNonneg`, stopping at
the first negative one), the number of bins (`binsLength`), and the counts (`binCountsBuf`) or the
sums of the weights (`binWeightsBuf`), added in place into a buffer of the result's type
(`Storage.modifyBuf`), unboxed for `float64`.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

/-- Replaces the entry at position `k` by `f` of it, in place when the buffer is not shared; nothing
happens past the end, as for `Array.modify`. -/
@[inline] def modifyBuf (b : Buf α) (k : Nat) (f : α → α) : Buf α :=
  if h : k < size b then set b k (f (get b k h)) h else b

theorem size_modifyBuf (b : Buf α) (k : Nat) (f : α → α) : size (modifyBuf b k f) = size b := by
  unfold modifyBuf; split <;> simp

end Storage

namespace NDArray

variable {α : Type} [Storage α]

/-- The value of an entry of `bincount`: converted to `int64` as NumPy does. -/
@[inline] def binInt [AsType α Int64] (v : α) : Int := (AsType.cast v : Int64).toInt

/-- Whether no entry of `x` is negative, after the conversion to `int64`, stopping at the first
negative one. -/
@[specialize] def binsNonneg [AsType α Int64] (x : NDArray α) : Bool :=
  uall x.shape.size fun i hi => decide (0 ≤ binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi)))

/-- The number of bins of `bincount`: one more than the largest value, at least `minlength`. -/
@[specialize] def binsLength [AsType α Int64] (x : NDArray α) (minlength : Nat) : Nat :=
  max (ufold x.shape.size (fun i hi m =>
    max m ((binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat + 1)) 0) minlength

/-- The counts of `bincount` in `len` bins, added in place. -/
@[specialize] def binCountsBuf [AsType α Int64] (x : NDArray α) (len : Nat) : Storage.Buf Nat :=
  ufold x.shape.size (fun i hi acc =>
    Storage.modifyBuf acc (binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat (· + 1))
    (Storage.ofFn len fun _ => 0)

/-- The sums of the weights of `bincount` in `len` bins, in the order of `x`, added in place. -/
@[specialize] def binWeightsBuf {β : Type} [Storage β] [AsType α Int64] [AsType β Float] (x : NDArray α) (w : NDArray β)
    (hw : w.shape.size = x.shape.size) (len : Nat) : Storage.Buf Float :=
  ufold x.shape.size (fun i hi acc =>
    Storage.modifyBuf acc (binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat
      (· + (AsType.cast (Storage.get w.buf i (by rw [w.size_buf, hw]; exact hi)) : Float)))
    (Storage.ofFn len fun _ => 0)

theorem size_ufold_modifyBuf {γ : Type} [Storage γ] (n : Nat) (k : (i : Nat) → i < n → Nat)
    (f : (i : Nat) → i < n → γ → γ) (init : Storage.Buf γ) :
    Storage.size (ufold n (fun i hi acc => Storage.modifyBuf acc (k i hi) (f i hi)) init) =
      Storage.size init := by
  rw [ufold_eq_fold]
  exact Nat.fold_induction _ init (fun _ c => Storage.size c = Storage.size init) rfl
    fun i hi c hc => by simp only [Storage.size_modifyBuf, hc]

theorem size_binCountsBuf [AsType α Int64] (x : NDArray α) (len : Nat) :
    Storage.size (binCountsBuf x len) = len := by
  rw [binCountsBuf, size_ufold_modifyBuf, Storage.size_ofFn]

theorem size_binWeightsBuf {β : Type} [Storage β] [AsType α Int64] [AsType β Float] (x : NDArray α) (w : NDArray β)
    (hw : w.shape.size = x.shape.size) (len : Nat) :
    Storage.size (binWeightsBuf x w hw len) = len := by
  rw [binWeightsBuf, size_ufold_modifyBuf, Storage.size_ofFn]

/-- `bincount?`, reading the buffer of `x` in place. -/
@[specialize] def bincountImpl? [AsType α Int64] (x : NDArray α) (minlength : Nat := 0) :
    Option (NDArray Nat) :=
  if x.ndim ≠ 1 then none
  else if binsNonneg x then
    let len := binsLength x minlength
    some ⟨[len], binCountsBuf x len, by rw [size_binCountsBuf]; simp⟩
  else none

/-- `bincountWeights?`, reading the buffers of `x` and `w` in place, and adding the weights in place
in a buffer of `float64`. -/
@[specialize] def bincountWeightsImpl? {β : Type} [Storage β] [AsType α Int64] [AsType β Float] (x : NDArray α)
    (w : NDArray β) (minlength : Nat := 0) : Option (NDArray Float) :=
  if x.ndim ≠ 1 then none
  else if binsNonneg x then
    if hw : w.ndim ≠ 1 ∨ w.shape.size ≠ x.shape.size then none
    else
      let len := binsLength x minlength
      some ⟨[len], binWeightsBuf x w (by lia) len, by rw [size_binWeightsBuf]; simp⟩
  else none

end NDArray

end Numeric
