/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Manipulation.Defs
public import Numeric.NDArray.Affine

/-!
# The code of the manipulation functions

The twins of the specifications of `Numeric.NDArray.Manipulation`, which the `@[csimp]` theorems
there substitute in compiled code: `gatherMidImpl` copies each row from a contiguous block of the
input (`Storage.gather3`), `gatherAxisImpl` reads the axes before and after the gathered axis as two
merged axes (`gatherAxisAux`), `reshapeImpl` copies nothing, and `permuteDimsImpl` and
`transposeImpl` are affine gathers (`gatherCert`).
-/

public section

universe u v

namespace Numeric

open Shape

/-- `dot` as a sum over positions. -/
theorem dot_eq_sum : ∀ (j : List Nat) (cs : List Int), j.length = cs.length →
    dot j cs = ((List.range j.length).map fun m => (j.getD m 0 : Int) * cs.getD m 0).sum
  | [], [], _ => by simp
  | x :: j, c :: cs, h => by
    rw [dot_cons_cons, dot_eq_sum j cs (by simpa using h), List.length_cons, List.range_succ_eq_map]
    simp [List.map_map, Function.comp_def]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem size_take_mul_drop {s : Shape} {k : Nat} (hk : k < s.length) :
    size (s.take k) * (s[k] * size (s.drop (k + 1))) = size s := by
  conv => rhs; rw [← List.take_append_getElem_cons_drop s hk]
  rw [size_append, size_cons]

theorem size_gatherAxis {s mid t : Shape} {k : Nat} (ht : t = s.take k ++ (mid ++ s.drop (k + 1))) :
    t.size = size (s.take k) * (size mid * size (s.drop (k + 1))) := by
  rw [ht, size_append, size_append]

namespace NDArray

variable {α : Type u} [Storage α]

/-- The code of `gatherMid`: `Storage.gather3`, which copies each row of `B` entries from a
contiguous block of `a`. -/
@[specialize] def gatherMidImpl (a : NDArray α) (t : Shape) (P M B S : Nat)
    (ht : t.size = P * (M * B)) (hS : P * S ≤ a.shape.size)
    (off : (i : Nat) → i < M → {o : Nat // o + B ≤ S}) : NDArray α where
  shape := t
  buf := Storage.gather3 a.buf P M B S (by rw [a.size_buf]; exact hS) off
  size_buf := by rw [Storage.size_gather3, ht]

/-- `gatherAxis`, with the number `B` of entries of the axes after `k` computed once. -/
@[specialize] def gatherAxisAux (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1))) (B : Nat)
    (hB : B = Shape.size (a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) : NDArray α :=
  if Shape.size (a.shape.take k) ≤ 1 then
    a.gatherMidImpl t (Shape.size (a.shape.take k)) mid.size B (a.shape[k]'hk * B)
      (by rw [hB]; exact size_gatherAxis ht)
      (by rw [hB, size_take_mul_drop hk]; exact Nat.le_refl _)
      fun i hi => ⟨(σ i hi).1 * B, Nat.mul_add_le_mul_of_lt (σ i hi).2⟩
  else
    -- Several slabs: the offsets are computed once, in a table.
    let tab := Array.ofFn fun i : Fin mid.size => (σ i i.2).1 * B
    a.gatherMidImpl t (Shape.size (a.shape.take k)) mid.size B (a.shape[k]'hk * B)
      (by rw [hB]; exact size_gatherAxis ht)
      (by rw [hB, size_take_mul_drop hk]; exact Nat.le_refl _)
      fun i hi => ⟨tab[i]'(by simpa [tab] using hi), by
        simp only [tab, Array.getElem_ofFn]
        exact Nat.mul_add_le_mul_of_lt (σ i hi).2⟩

/-- The code of `gatherAxis`: the axes before and after `k` are read as two merged axes, so that
each output row of the axes after `k` is a contiguous copy (`gatherMid`). -/
@[specialize] def gatherAxisImpl (a : NDArray α) (k : Nat) (hk : k < a.shape.length) (mid t : Shape)
    (ht : t = a.shape.take k ++ (mid ++ a.shape.drop (k + 1)))
    (σ : (i : Nat) → i < mid.size → {x : Nat // x < a.shape[k]'hk}) : NDArray α :=
  a.gatherAxisAux k hk mid t ht _ rfl σ

/-- The code of `reshape`: the buffer of `a`, with the shape `s`. -/
def reshapeImpl (a : NDArray α) (s : Shape) (h : s.size = a.shape.size) : NDArray α where
  shape := s
  buf := a.buf
  size_buf := by rw [a.size_buf, h]

/-- The affine certificate of `permuteDims`: the source of `j` has the position `dot j st`, where
`st` lists the row-major strides of the input in the order of `p`. -/
theorem dot_permuteSource {p : List Nat} {n : Nat} (hp : IsPermutation p n) {j : List Nat}
    (hj : j.length = n) (cs : List Int) (hcs : cs.length = n) :
    dot (permuteSource p n j) cs = dot j (p.map fun k => cs.getD k 0) := by
  have hpl := hp.length_eq
  rw [dot_eq_sum _ _ (by simp [permuteSource, hcs]), dot_eq_sum _ _ (by simp [hj, hpl])]
  simp only [permuteSource, List.length_map, List.length_range, hj]
  -- Reindex the left-hand side by the permutation.
  have hF : (List.range n).map (fun m => (((List.range n).map fun m => j.getD (p.idxOf m) 0).getD m 0 : Int) *
      cs.getD m 0) = (List.range n).map (fun m => (j.getD (p.idxOf m) 0 : Int) * cs.getD m 0) := by
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    simp [List.getD_eq_getElem?_getD, hm]
  have hmap : ∀ F : Nat → Int, p.map F = (List.range n).map (fun k => F (p.getD k 0)) := by
    intro F
    apply List.ext_getElem (by simp [hpl])
    intro i h₁ h₂
    have hi : i < p.length := by simpa using h₁
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hF, ← List.Perm.sum_int (List.Perm.map _ hp), hmap]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hkp : k < p.length := by lia
  have hidx : p.idxOf (p.getD k 0) = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp, Option.getD_some]
    exact hp.nodup.idxOf_getElem k hkp
  rw [hidx]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkp]

theorem length_permStrides {s : Shape} {p : List Nat} :
    (p.map fun k => (cstrides s).getD k 0).length = (permuteShape s p).length := by
  simp [permuteShape]

/-- `permuteDims` as an affine gather, computed row by row. -/
@[specialize] def permuteDimsImpl (a : NDArray α) (p : List Nat) (hp : IsPermutation p a.ndim) :
    NDArray α :=
  a.gatherCert (permuteShape a.shape p) (permuteSource p a.ndim)
    (fun _ hj => inBounds_permuteSource hp hj) 0 (p.map fun k => (cstrides a.shape).getD k 0)
    length_permStrides fun j hj => by
      have hjl : j.length = a.ndim := by
        rw [hj.length_eq]; simp [permuteShape, hp.length_eq]
      rw [flatIndex_eq_dot, Int.zero_add,
        dot_permuteSource hp hjl _ (by simp [ndim])]

/-- `transpose` as `permuteDimsImpl` with the axes in reverse order. -/
def transposeImpl (a : NDArray α) : NDArray α :=
  a.permuteDimsImpl (List.range a.ndim).reverse (isPermutation_reverse_range _)

end NDArray

end Numeric
