/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Assign.Impl
import all Numeric.NDArray.Assign.Impl

/-!
# Properties of `Numeric.NDArray.Assign.Impl`

What the loops of `put` and `place` compute, which the `@[csimp]` theorems of
`Numeric.NDArray.Assign` use: the writes of `writeCyclic`, starting at the value `k`
(`writeCyclicFrom`). `putLoop` performs them at the positions `putPosition` gives, when it gives
them all (`putLoop_map`); `placeLoop` at the positions of the true entries of the mask
(`toArray_placeLoop`); `anyTrue` is whether some entry is true (`anyTrue_eq_false_iff`,
`anyTrue_eq`).
-/

public section

universe u

namespace Numeric

/-- The writes of `writeCyclic xs ps vs`, the value of the `j`-th position being the value `k + j`
of `vs`, cyclically. -/
@[expose] def writeCyclicFrom {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α) (k : Nat) :
    Array α :=
  (ps.zipIdx k).foldl (fun acc (p, r) => if h : 0 < vs.size then acc.set! p (vs[r % vs.size]'(
    Nat.mod_lt _ h)) else acc) xs

theorem writeCyclic_eq_writeCyclicFrom {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α) :
    writeCyclic xs ps vs = writeCyclicFrom xs ps vs 0 := by rfl

@[simp] theorem writeCyclicFrom_nil {α : Type u} (xs : Array α) (vs : Array α) (k : Nat) :
    writeCyclicFrom xs [] vs k = xs := by rfl

theorem writeCyclicFrom_cons {α : Type u} (xs : Array α) (p : Nat) (ps : List Nat) (vs : Array α)
    (k : Nat) (hv : 0 < vs.size) :
    writeCyclicFrom xs (p :: ps) vs k =
      writeCyclicFrom (xs.setIfInBounds p (vs[k % vs.size]'(Nat.mod_lt _ hv))) ps vs (k + 1) := by
  simp [writeCyclicFrom, hv]

/-- With no values, `writeCyclic` writes nothing. -/
theorem writeCyclicFrom_of_size_eq_zero {α : Type u} (xs : Array α) (ps : List Nat) (vs : Array α)
    (k : Nat) (hv : vs.size = 0) : writeCyclicFrom xs ps vs k = xs := by
  induction ps generalizing xs k with
  | nil => rfl
  | cons p ps ih =>
    simp only [writeCyclicFrom, List.zipIdx_cons, List.foldl_cons, hv, Nat.lt_irrefl,
      ↓reduceDIte] at ih ⊢
    exact ih xs (k + 1)

namespace Storage

variable {α : Type u} [Storage α]

theorem nextCyclic_eq_mod {m r k : Nat} (hm : 0 < m) (h : r = k % m) :
    nextCyclic m r = (k + 1) % m := by
  subst h
  have e1 : (k + 1) % m = (k % m + 1) % m := (Nat.mod_add_mod k m 1).symm
  rw [e1]
  unfold nextCyclic
  have hk := Nat.mod_lt k hm
  split
  · rename_i e
    rw [e, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (a := k % m + 1) (by lia)]

theorem toArray_set_eq_setIfInBounds (b : Buf α) (p : Nat) (x : α) (h : p < size b) :
    toArray (set b p x h) = (toArray b).setIfInBounds p x := by
  have h' : p < (toArray b).size := by rw [← size_eq]; exact h
  rw [toArray_set, Array.setIfInBounds_def]
  simp only [h', ↓reduceDIte]

/-- `putLoop` performs the writes of `writeCyclic` at the positions that `putPosition` gives, or
fails when `putPosition` rejects an index. -/
theorem putLoop_map (mode : PutMode) (n : Nat) (vb : Buf α) :
    ∀ (ind : List Int) (k r : Nat) (hr : r < size vb), r = k % size vb → ∀ (acc : Buf α)
      (hacc : size acc = n),
      (putLoop mode n vb ind r hr acc hacc).map (fun c => toArray c.1) =
        (ind.mapM (putPosition mode n)).map fun ps =>
          writeCyclicFrom (toArray acc) ps (toArray vb) k
  | [], _, _, _, _, _, _ => by simp [putLoop]
  | i :: rest, k, r, hr, hk, acc, hacc => by
    have hv : 0 < size vb := by lia
    have hv' : 0 < (toArray vb).size := by rw [← size_eq]; exact hv
    have hx : get vb r hr = (toArray vb)[k % (toArray vb).size]'(Nat.mod_lt _ hv') := by
      rw [get_eq]; simp only [← size_eq, ← hk]
    unfold putLoop
    cases hp : putPosition mode n i with
    | none => simp [hp]
    | some p =>
      simp only [List.mapM_cons, hp, Option.bind_eq_bind, Option.bind_some]
      have hnext := nextCyclic_eq_mod hv hk
      split
      · rename_i hpn
        rw [putLoop_map mode n vb rest (k + 1) _ _ hnext]
        cases rest.mapM (putPosition mode n) with
        | none => rfl
        | some ps =>
          simp only [Option.map_some, Option.bind_some, Option.pure_def]
          rw [writeCyclicFrom_cons _ _ _ _ _ hv', toArray_set_eq_setIfInBounds, hx]
      · rename_i hpn
        rw [putLoop_map mode n vb rest (k + 1) _ _ hnext]
        cases rest.mapM (putPosition mode n) with
        | none => rfl
        | some ps =>
          simp only [Option.map_some, Option.bind_some, Option.pure_def]
          rw [writeCyclicFrom_cons _ _ _ _ _ hv', Array.setIfInBounds_eq_of_size_le (by
            rw [← size_eq, hacc]; lia)]

/-- `placeLoop` from the position `p` performs the writes of `writeCyclic` at the positions from
`p` on where the mask is true. -/
theorem toArray_placeLoop (mb : Buf Bool) (vb : Buf α) (n : Nat) (hm : size mb = n) (p r : Nat)
    (hr : r < size vb) (acc : Buf α) (hacc : size acc = n) (k : Nat) (hk : r = k % size vb) :
    toArray (placeLoop mb vb n hm p r hr acc hacc) =
      writeCyclicFrom (toArray acc)
        ((List.range' p (n - p)).filter fun q => (toArray mb).getD q false) (toArray vb) k := by
  have hv : 0 < size vb := by lia
  have hv' : 0 < (toArray vb).size := by rw [← size_eq]; exact hv
  rw [placeLoop]
  split
  · rename_i hp
    have e : n - p = (n - (p + 1)) + 1 := by lia
    rw [e, List.range'_succ, List.filter_cons]
    have hg : (toArray mb).getD p false = get mb p (by rw [hm]; exact hp) := by
      rw [get_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem]; rfl
    rw [hg]
    by_cases hmp : get mb p (by rw [hm]; exact hp) = true
    · simp only [hmp, ↓reduceIte]
      rw [toArray_placeLoop mb vb n hm (p + 1) _ _ _ _ (k + 1) (nextCyclic_eq_mod hv hk),
        writeCyclicFrom_cons _ _ _ _ _ hv', toArray_set_eq_setIfInBounds]
      congr 2
      rw [get_eq]; simp only [← size_eq, ← hk]
    · simp only [hmp, Bool.false_eq_true, ↓reduceIte]
      exact toArray_placeLoop mb vb n hm (p + 1) _ _ _ _ k hk
  · rename_i hp
    have e : n - p = 0 := by lia
    rw [e]
    rfl
termination_by n - p

/-- No entry of `mb` is true. -/
theorem anyTrue_eq_false_iff (mb : Buf Bool) :
    anyTrue mb = false ↔ ∀ q (hq : q < size mb), get mb q hq = false := by
  rw [anyTrue, Bool.not_eq_false', uall_eq_true_iff]
  simp

/-- `anyTrue` is whether the list of the positions of the true entries is not empty. -/
theorem anyTrue_eq (mb : Buf Bool) :
    anyTrue mb = !((List.range (size mb)).filter fun p => (toArray mb).getD p false).isEmpty := by
  have key : anyTrue mb = false ↔
      ((List.range (size mb)).filter fun p => (toArray mb).getD p false).isEmpty = true := by
    rw [anyTrue_eq_false_iff, List.isEmpty_iff, List.filter_eq_nil_iff]
    simp only [List.mem_range]
    constructor
    · intro H q hq
      have := H q hq
      have hq' : q < (toArray mb).size := by rw [← size_eq]; exact hq
      rw [get_eq] at this
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq', this]
    · intro H q hq
      have := H q hq
      have hq' : q < (toArray mb).size := by rw [← size_eq]; exact hq
      rw [get_eq]
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq'] using this
  cases h : anyTrue mb <;>
    cases h' : ((List.range (size mb)).filter fun p => (toArray mb).getD p false).isEmpty
  · exact absurd ((key.1 h).symm.trans h') (by decide)
  · rfl
  · rfl
  · exact absurd (h.symm.trans (key.2 h')) (by decide)

end Storage

end Numeric
