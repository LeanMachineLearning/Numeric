/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Assign.Defs
public import Numeric.NDArray.Basic
public import Numeric.Storage.All

/-!
# The code of `put` and `place`

The twins of the specifications `put?` and `place?` of `Numeric.NDArray.Assign`, which the
`@[csimp]` theorems there substitute in compiled code. They write the values into the buffer of the
array, which is copied once if it is shared and then written in place, instead of converting it to
an `Array` and back:

* `putImpl?` goes through the indices in order (`Storage.putLoop`), and stops at the first one that
  `putPosition` rejects;
* `placeImpl?` goes through the mask in order (`Storage.placeLoop`).

Both cycle through the values with a counter that wraps around, without a division per entry.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

/-- The position of the next value, cycling through `m` values. -/
@[inline] def nextCyclic (m r : Nat) : Nat := if r + 1 = m then 0 else r + 1

theorem nextCyclic_lt {m r : Nat} (h : r < m) : nextCyclic m r < m := by
  unfold nextCyclic; split <;> lia

/-- The writes of `put?`: for each index `i` of `ind` in order, the value at position `r` of `vb`
(`r` cycling through the values) at the position `putPosition mode n i` of `acc`, or `none` at the
first index that `putPosition` rejects. A position past the end, which `putPosition` never gives,
leaves `acc` unchanged, as `Array.set!` does. -/
@[specialize] def putLoop (mode : PutMode) (n : Nat) (vb : Buf α) :
    (ind : List Int) → (r : Nat) → r < size vb → (acc : Buf α) → size acc = n →
      Option {c : Buf α // size c = n}
  | [], _, _, acc, hacc => some ⟨acc, hacc⟩
  | i :: rest, r, hr, acc, hacc =>
    match putPosition mode n i with
    | none => none
    | some p =>
      if hp : p < n then
        putLoop mode n vb rest (nextCyclic (size vb) r) (nextCyclic_lt hr)
          (set acc p (get vb r hr) (by rw [hacc]; exact hp)) (by rw [size_set, hacc])
      else putLoop mode n vb rest (nextCyclic (size vb) r) (nextCyclic_lt hr) acc hacc

/-- The writes of `place?`: for each position `p ≥ start` of `acc` where the mask `mb` is true, in
order, the value at position `r` of `vb`, `r` cycling through the values. -/
@[specialize] def placeLoop (mb : Buf Bool) (vb : Buf α) (n : Nat) (hm : size mb = n)
    (p r : Nat) (hr : r < size vb) (acc : Buf α) (hacc : size acc = n) : Buf α :=
  if hp : p < n then
    if get mb p (by rw [hm]; exact hp) then
      placeLoop mb vb n hm (p + 1) (nextCyclic (size vb) r) (nextCyclic_lt hr)
        (set acc p (get vb r hr) (by rw [hacc]; exact hp)) (by rw [size_set, hacc])
    else placeLoop mb vb n hm (p + 1) r hr acc hacc
  else acc
termination_by n - p

theorem size_placeLoop (mb : Buf Bool) (vb : Buf α) (n : Nat) (hm : size mb = n) (p r : Nat)
    (hr : r < size vb) (acc : Buf α) (hacc : size acc = n) :
    size (placeLoop mb vb n hm p r hr acc hacc) = n := by
  induction p, r, hr, acc, hacc using placeLoop.induct mb vb n hm with
  | case1 p r hr acc hacc hp hmp ih =>
    rw [placeLoop]; simp only [hp, ↓reduceDIte, hmp, ↓reduceIte]; exact ih
  | case2 p r hr acc hacc hp hmp ih => rw [placeLoop]; simp only [hp, ↓reduceDIte, hmp]; exact ih
  | case3 p r hr acc hacc hp => rw [placeLoop]; simp only [hp, ↓reduceDIte]; exact hacc

/-- Whether some entry of `mb` is true. -/
@[inline] def anyTrue (mb : Buf Bool) : Bool :=
  !uall (size mb) fun p hp => !get mb p hp

end Storage

namespace NDArray

variable {α : Type u} [Storage α]

/-- `put?`, writing into the buffer of `a`, in place when it is not shared. -/
@[specialize] def putImpl? (a : NDArray α) (ind : List Int) (v : NDArray α)
    (mode : PutMode := .raise) : Option (NDArray α) :=
  if ind.isEmpty then some a
  else if a.shape.size = 0 then none
  else if hv : v.shape.size = 0 then some a
  else
    (Storage.putLoop mode a.shape.size v.buf ind 0 (by rw [v.size_buf]; lia) a.buf a.size_buf).map
      fun c => ⟨a.shape, c.1, c.2⟩

/-- `place?`, writing into the buffer of `a`, in place when it is not shared. -/
@[specialize] def placeImpl? (a : NDArray α) (mask : NDArray Bool) (vals : NDArray α) :
    Option (NDArray α) :=
  if hm : mask.shape.size = a.shape.size then
    if hv : vals.shape.size = 0 then
      if Storage.anyTrue mask.buf then none else some a
    else
      some ⟨a.shape, Storage.placeLoop mask.buf vals.buf a.shape.size
        (by rw [mask.size_buf, hm]) 0 0 (by rw [vals.size_buf]; lia) a.buf a.size_buf,
        Storage.size_placeLoop ..⟩
  else none

end NDArray

end Numeric
