/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Init

/-!
# Byte arrays

Facts about `ByteArray`: the bytes of `ByteArray.copySlice` when it appends to its destination, and
the bytes that are at most `1`.

These results are about Lean core's definitions only: they mention none of Numeric's definitions,
and this file imports only Lean core. They are named in core's namespaces `ByteArray` and `UInt8`, as
candidates for Lean core.
-/

@[expose] public section

namespace ByteArray

/-- Copying a slice to the end of `dest` appends it. -/
theorem data_copySlice_size (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (len : Nat)
    (exact : Bool) :
    (src.copySlice srcOff dest dest.size len exact).data =
      dest.data ++ src.data.extract srcOff (srcOff + len) := by
  simp only [copySlice, size_data]
  have h₁ : dest.data.extract 0 dest.size = dest.data := by
    rw [← size_data, Array.extract_size]
  have h₂ : dest.data.extract (dest.size + min len (src.size - srcOff)) dest.size = #[] :=
    Array.extract_eq_empty_of_le (by simp only [size_data]; lia)
  rw [h₁, h₂, Array.append_empty]

/-- Copying a slice to the end of `dest` adds the length of the slice, cut at the end of `src`, to
the size of `dest`. -/
theorem size_copySlice_size (src : ByteArray) (srcOff : Nat) (dest : ByteArray) (len : Nat)
    (exact : Bool) :
    (src.copySlice srcOff dest dest.size len exact).size =
      dest.size + (min (srcOff + len) src.size - srcOff) := by
  rw [← size_data, data_copySlice_size]
  simp

/-- Copying a slice of `src` to the end of `dest` appends its bytes. -/
theorem data_copySlice_size_eq_ofFn (src : ByteArray) (start : Nat) (dest : ByteArray)
    (len : Nat) (exact : Bool) (h : start + len ≤ src.size) :
    (src.copySlice start dest dest.size len exact).data =
      dest.data ++ Array.ofFn (fun l : Fin len => src.data[start + l.val]'(by simp; lia)) := by
  rw [data_copySlice_size]
  congr 1
  apply Array.ext (by simp; lia)
  intro i _ _
  simp

end ByteArray

namespace UInt8

/-- A byte that is at most `1` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_le_one {x : UInt8} (h : x ≤ 1) : x = 0 ∨ x = 1 := by
  rw [UInt8.le_iff_toNat_le] at h
  have : x.toNat = 0 ∨ x.toNat = 1 := by simp at h; lia
  rcases this with h | h
  · exact Or.inl (UInt8.toNat_inj.1 (by simp [h]))
  · exact Or.inr (UInt8.toNat_inj.1 (by simp [h]))

end UInt8
