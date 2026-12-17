/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Linalg
public import Numeric.NDArray.Contraction
public import Numeric.NDArray.Dims
import all Numeric.NDArray.Linalg
import all Numeric.NDArray.Dims

/-!
# `dot`, `inner`, `vdot` and `kron`

* `dot?` is NumPy's `dot(a, b)`: the product with a 0-dimensional array; otherwise the sum over the
  last axis of `a` and the second-to-last axis of `b` (the only axis if `b` is 1-dimensional), by
  `tensordotAxes?`.
* `inner?` is NumPy's `inner(a, b)`: the sum over the last axes of `a` and `b`.
* `vdot?` is NumPy's `vdot(a, b)`: the sum of the products of the conjugates of the entries of the
  flattened `a` with the entries of the flattened `b` (`vdotCore?` without the conjugation).
* `kron` is NumPy's `kron(a, b)`: with the shapes padded on the left by `1`s to the same number of
  axes, the entry at `(i_k * n_k + j_k)_k` is `a[i] * b[j]` (`n` the shape of `b`). This is its
  specification; its code `kronImpl` (`kron_eq_kronImpl`) is the broadcast product of `a` and `b`
  reshaped with interleaved axes, reshaped to the products of the shapes.
-/

public section

universe u

namespace Numeric

open Shape

/-- The axes of `s` and `t` interleaved: `[s₀, t₀, s₁, t₁, …]`. -/
@[expose] def interleaveShapes : Shape → Shape → Shape
  | x :: s, y :: t => x :: y :: interleaveShapes s t
  | _, _ => []


theorem size_interleaveShapes_ones : (s : Shape) →
    Shape.size (interleaveShapes s (List.replicate s.length 1)) = Shape.size s
  | [] => rfl
  | x :: s => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, Shape.size_cons,
      size_interleaveShapes_ones s, Nat.one_mul]

theorem size_interleaveShapes_ones_left : (s : Shape) →
    Shape.size (interleaveShapes (List.replicate s.length 1) s) = Shape.size s
  | [] => rfl
  | x :: s => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, Shape.size_cons,
      size_interleaveShapes_ones_left s, Nat.one_mul]

/-! ### `kron` -/

theorem broadcastCombine_interleave : {s t : Shape} → s.length = t.length →
    broadcastCombine (interleaveShapes s (List.replicate s.length 1))
      (interleaveShapes (List.replicate t.length 1) t) = some (interleaveShapes s t)
  | [], [], _ => rfl
  | x :: s, y :: t, h => by
    have ih := broadcastCombine_interleave (s := s) (t := t) (by simpa using h)
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, broadcastCombine, ih]
    by_cases hy : y = 1
    · subst hy; simp
    · simp [hy]

theorem length_interleaveShapes : {s t : Shape} → s.length = t.length →
    (interleaveShapes s t).length = 2 * s.length
  | [], [], _ => rfl
  | x :: s, y :: t, h => by
    simp only [interleaveShapes, List.length_cons, length_interleaveShapes (s := s) (t := t)
      (by simpa using h)]
    lia

/-- The arrays reshaped with interleaved axes broadcast to the interleaved shapes. -/
theorem broadcastShapes_interleave {s t : Shape} (h : s.length = t.length) :
    broadcastShapes (interleaveShapes s (List.replicate s.length 1))
      (interleaveShapes (List.replicate t.length 1) t) = some (interleaveShapes s t) := by
  have h1 : (interleaveShapes s (List.replicate s.length 1)).length = 2 * s.length :=
    length_interleaveShapes (by simp)
  have h2 : (interleaveShapes (List.replicate t.length 1) t).length = 2 * s.length := by
    rw [length_interleaveShapes (by simp)]; simp [h]
  unfold broadcastShapes
  rw [h1, h2, Nat.max_self]
  have hp : ∀ u : Shape, u.length = 2 * s.length → padLeft u (2 * s.length) = u := by
    intro u hu; simp [padLeft, hu]
  rw [hp _ h1, hp _ h2]
  exact broadcastCombine_interleave h

theorem size_interleaveShapes : {s t : Shape} → s.length = t.length →
    Shape.size (interleaveShapes s t) = Shape.size (List.zipWith (· * ·) s t)
  | [], [], _ => rfl
  | x :: s, y :: t, h => by
    simp only [interleaveShapes, List.zipWith_cons_cons, size_cons,
      size_interleaveShapes (s := s) (t := t) (by simpa using h), Nat.mul_assoc]

/-! ### `kron` -/

/-- For a multi-index `j` of the shape of the products `s * t`, the quotients `j / t` form a
multi-index of `s`. -/
theorem inBounds_zipWith_div : {s t : Shape} → {j : List Nat} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) → InBounds (List.zipWith (· / ·) j t) s
  | [], [], [], _, _ => trivial
  | x :: s, y :: t, j :: js, hl, hj => by
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
    exact ⟨(Nat.div_lt_iff_lt_mul hy).2 hj.1, inBounds_zipWith_div (by simpa using hl) hj.2⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => by simp at hj

/-- For a multi-index `j` of the shape of the products `s * t`, the remainders `j % t` form a
multi-index of `t`. -/
theorem inBounds_zipWith_mod_right : {s t : Shape} → {j : List Nat} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) → InBounds (List.zipWith (· % ·) j t) t
  | [], [], [], _, _ => trivial
  | x :: s, y :: t, j :: js, hl, hj => by
    have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
    exact ⟨Nat.mod_lt _ hy, inBounds_zipWith_mod_right (by simpa using hl) hj.2⟩
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => by simp at hj

theorem inBounds_interleaveShapes : {s t : Shape} → {i k : List Nat} → InBounds i s →
    InBounds k t → s.length = t.length → InBounds (interleaveShapes i k) (interleaveShapes s t)
  | [], [], [], [], _, _, _ => trivial
  | x :: s, y :: t, i :: is, k :: ks, hi, hk, hl =>
    ⟨hi.1, hk.1, inBounds_interleaveShapes hi.2 hk.2 (by simpa using hl)⟩
  | [], _ :: _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, hl => by simp at hl
  | [], [], _ :: _, _, hi, _, _ => by simp at hi
  | [], [], [], _ :: _, _, hk, _ => by simp at hk
  | _ :: _, _ :: _, [], _, hi, _, _ => by simp at hi
  | _ :: _, _ :: _, _ :: _, [], _, hk, _ => by simp at hk

/-- The multi-index of the quotients and remainders of `j`, interleaved, has the position of `j`:
the interleaved shape and the shape of the products have the same row-major order. -/
theorem flatIndex_interleaveShapes_divMod : {s t : Shape} → {j : List Nat} → s.length = t.length →
    InBounds j (List.zipWith (· * ·) s t) →
    flatIndex (interleaveShapes s t)
        (interleaveShapes (List.zipWith (· / ·) j t) (List.zipWith (· % ·) j t)) =
      flatIndex (List.zipWith (· * ·) s t) j
  | [], [], [], _, _ => rfl
  | x :: s, y :: t, j :: js, hl, hj => by
    have ih := flatIndex_interleaveShapes_divMod (s := s) (t := t) (j := js) (by simpa using hl) hj.2
    simp only [List.zipWith_cons_cons, interleaveShapes, flatIndex_cons_cons, size_cons, ih,
      size_interleaveShapes (s := s) (t := t) (by simpa using hl)]
    generalize Shape.size (List.zipWith (· * ·) s t) = S
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.div_add_mod']
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, hj => by simp at hj

/-- Broadcasting to the interleaved shape reads `a`, reshaped with axes of length one at the odd
positions, at the quotients. -/
theorem broadcastIndexAux_interleaveShapes_ones : {s : Shape} → {i k : List Nat} → InBounds i s →
    k.length = s.length →
    broadcastIndexAux (interleaveShapes s (List.replicate s.length 1)) (interleaveShapes i k) =
      interleaveShapes i (List.replicate i.length 0)
  | [], [], [], _, _ => rfl
  | x :: s, i :: is, k :: ks, hi, hk => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, broadcastIndexAux,
      ↓reduceIte, broadcastIndexAux_interleaveShapes_ones hi.2 (by simpa using hk), List.cons.injEq,
      and_true]
    split
    · have := hi.1; lia
    · rfl
  | [], _ :: _, _, hi, _ => by simp at hi
  | _ :: _, [], _, hi, _ => by simp at hi
  | _ :: _, _ :: _, [], _, hk => by simp at hk

/-- Broadcasting to the interleaved shape reads `b`, reshaped with axes of length one at the even
positions, at the remainders. -/
theorem broadcastIndexAux_ones_interleaveShapes : {t : Shape} → {i k : List Nat} → InBounds k t →
    i.length = t.length →
    broadcastIndexAux (interleaveShapes (List.replicate t.length 1) t) (interleaveShapes i k) =
      interleaveShapes (List.replicate k.length 0) k
  | [], [], [], _, _ => rfl
  | y :: t, i :: is, k :: ks, hk, hi => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, broadcastIndexAux,
      ↓reduceIte, broadcastIndexAux_ones_interleaveShapes hk.2 (by simpa using hi),
      List.cons.injEq, true_and, and_true]
    split
    · have := hk.1; lia
    · rfl
  | [], _ :: _, _, _, hi => by simp at hi
  | [], [], _ :: _, hk, _ => by simp at hk
  | _ :: _, _, [], hk, _ => by simp at hk
  | _ :: _, [], _ :: _, _, hi => by simp at hi

theorem flatIndex_interleaveShapes_ones : {s : Shape} → {i : List Nat} → i.length = s.length →
    flatIndex (interleaveShapes s (List.replicate s.length 1))
      (interleaveShapes i (List.replicate i.length 0)) = flatIndex s i
  | [], [], _ => rfl
  | x :: s, i :: is, hi => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, flatIndex_cons_cons,
      size_cons, size_interleaveShapes_ones, Nat.one_mul, Nat.zero_mul, Nat.zero_add,
      flatIndex_interleaveShapes_ones (s := s) (i := is) (by simpa using hi)]
  | [], _ :: _, hi => by simp at hi
  | _ :: _, [], hi => by simp at hi

theorem flatIndex_ones_interleaveShapes : {t : Shape} → {k : List Nat} → k.length = t.length →
    flatIndex (interleaveShapes (List.replicate t.length 1) t)
      (interleaveShapes (List.replicate k.length 0) k) = flatIndex t k
  | [], [], _ => rfl
  | y :: t, k :: ks, hk => by
    simp only [List.length_cons, List.replicate_succ, interleaveShapes, flatIndex_cons_cons,
      size_cons, size_interleaveShapes_ones_left, Nat.zero_mul, Nat.zero_add,
      flatIndex_ones_interleaveShapes (t := t) (k := ks) (by simpa using hk)]
  | [], _ :: _, hk => by simp at hk
  | _ :: _, [], hk => by simp at hk

/-- A multi-index of a shape padded on the left by `1`s: its leading coordinates are `0`, and the
others form a multi-index of the shape. -/
theorem InBounds.drop_padLeft {s : Shape} {n : Nat} {i : List Nat} (h : InBounds i (padLeft s n)) :
    InBounds (i.drop (n - s.length)) s := by
  have := h.drop (n - s.length)
  simpa [padLeft] using this

theorem flatIndex_padLeft {s : Shape} {n : Nat} {i : List Nat} (h : InBounds i (padLeft s n)) :
    flatIndex (padLeft s n) i = flatIndex s (i.drop (n - s.length)) := by
  have hl : (i.take (n - s.length)).length = (List.replicate (n - s.length) 1).length := by
    have := h.length_eq; simp [padLeft] at this ⊢; lia
  have h' : InBounds (i.take (n - s.length) ++ i.drop (n - s.length))
      (List.replicate (n - s.length) 1 ++ s) := by rw [List.take_append_drop]; exact h
  have h0 := InBounds.eq_replicate_zero (h'.append_left hl)
  conv => lhs; rw [padLeft, ← List.take_append_drop (n - s.length) i]
  rw [flatIndex_append hl, h0]
  have : flatIndex (List.replicate (n - s.length) 1) (List.replicate (n - s.length) 0) = 0 := by
    have := flatIndex_lt (inBounds_replicate_zero (n - s.length) (n := 1) (by decide))
    simp at this; lia
  rw [this, Nat.zero_mul, Nat.zero_add]

namespace NDArray

variable {α : Type u} [Storage α]

/-- NumPy's `dot(a, b)`. `none` where NumPy raises: the summed axes have different lengths. -/
@[expose] def dot? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
  else if b.ndim = 1 then tensordotAxes? a b [-1] [0]
  else tensordotAxes? a b [-1] [-2]

/-- NumPy's `inner(a, b)`. `none` where NumPy raises: the last axes have different lengths. -/
@[expose] def inner? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.ndim = 0 ∨ b.ndim = 0 then zipWith? (· * ·) a b
  else tensordotAxes? a b [-1] [-1]

/-- `vdot` without the conjugation: the sum of the products of the entries of `a` and `b` in
row-major order. `none` if the arrays have different sizes. -/
@[expose] def vdotCore? [Add α] [Mul α] [Zero α] (a b : NDArray α) : Option (NDArray α) :=
  if a.shape.size = b.shape.size then tensordotAxes? a.ravel b.ravel [0] [0] else none

/-- NumPy's `vdot(a, b)`: the sum of the products of the conjugates of the entries of `a` with the
entries of `b`, in row-major order. `none` if the arrays have different sizes. On real entries the
conjugation does nothing. -/
@[expose] def vdot? [Add α] [Mul α] [Zero α] [Conjugate α] (a b : NDArray α) : Option (NDArray α) :=
  vdotCore? a.conjugate b

/-- The multi-index of `a` read by `kron` at `j`: the quotients of `j` by the padded shape of `b`,
without the coordinates of the axes added by the padding. -/
theorem inBounds_kron_left {s t : Shape} {n : Nat} (hs : s.length ≤ n) (ht : t.length ≤ n)
    {j : List Nat} (hj : InBounds j (List.zipWith (· * ·) (padLeft s n) (padLeft t n))) :
    InBounds ((List.zipWith (· / ·) j (padLeft t n)).drop (n - s.length)) s :=
  (inBounds_zipWith_div (by simp only [length_padLeft]; lia) hj).drop_padLeft

/-- The multi-index of `b` read by `kron` at `j`: the remainders of `j` by the padded shape of `b`,
without the coordinates of the axes added by the padding. -/
theorem inBounds_kron_right {s t : Shape} {n : Nat} (hs : s.length ≤ n) (ht : t.length ≤ n)
    {j : List Nat} (hj : InBounds j (List.zipWith (· * ·) (padLeft s n) (padLeft t n))) :
    InBounds ((List.zipWith (· % ·) j (padLeft t n)).drop (n - t.length)) t :=
  (inBounds_zipWith_mod_right (by simp only [length_padLeft]; lia) hj).drop_padLeft

/-- NumPy's `kron(a, b)`: with the shapes of `a` and `b` padded on the left by `1`s to the same
number of axes, and `t` the padded shape of `b`, the entry at `j` is `a[j / t] * b[j % t]` (quotients
and remainders taken axis by axis), without the coordinates of the axes added by the padding.

This is the specification; the code is `kronImpl` (`kron_eq_kronImpl`). -/
@[expose] noncomputable def kron [Mul α] (a b : NDArray α) : NDArray α :=
  ofFn (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim))) fun j hj =>
    a[(List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
        (Nat.max a.ndim b.ndim - a.ndim)]'(inBounds_kron_left (by simp only [ndim]; lia)
          (by simp only [ndim]; lia) hj) *
      b[(List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
        (Nat.max a.ndim b.ndim - b.ndim)]'(inBounds_kron_right (by simp only [ndim]; lia)
          (by simp only [ndim]; lia) hj)

/-- `kron` as the broadcast product of `a` and `b` reshaped with interleaved axes, reshaped to the
products of the padded shapes. -/
def kronImpl [Mul α] (a b : NDArray α) : NDArray α :=
  let n := Nat.max a.ndim b.ndim
  let sa := padLeft a.shape n
  let sb := padLeft b.shape n
  let a' := a.reshape (interleaveShapes sa (List.replicate sa.length 1))
    (by rw [size_interleaveShapes_ones, size_padLeft])
  let b' := b.reshape (interleaveShapes (List.replicate sb.length 1) sb)
    (by rw [size_interleaveShapes_ones_left, size_padLeft])
  match h : broadcastShapes a'.shape b'.shape with
  | some r =>
    let p := zipWith (· * ·) a' b' r h
    if hs : Shape.size (List.zipWith (· * ·) sa sb) = p.shape.size then
      p.reshape (List.zipWith (· * ·) sa sb) hs
    else p
  | none => a

@[simp] theorem shape_kronImpl [Mul α] (a b : NDArray α) :
    (a.kronImpl b).shape = List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim)) := by
  have hl : (padLeft a.shape (Nat.max a.ndim b.ndim)).length =
      (padLeft b.shape (Nat.max a.ndim b.ndim)).length := by
    simp only [length_padLeft, ndim]; lia
  unfold kronImpl
  dsimp only
  split
  · rename_i r h
    rw [shape_reshape, shape_reshape, broadcastShapes_interleave (by simpa using hl)] at h
    cases h
    have hs : Shape.size (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
        (padLeft b.shape (Nat.max a.ndim b.ndim))) = Shape.size (interleaveShapes
          (padLeft a.shape (Nat.max a.ndim b.ndim)) (padLeft b.shape (Nat.max a.ndim b.ndim))) :=
      (size_interleaveShapes hl).symm
    simp only [shape_zipWith, hs, ↓reduceDIte, shape_reshape]
  · rename_i h
    rw [shape_reshape, shape_reshape, broadcastShapes_interleave (by simpa using hl)] at h
    cases h

/-- `kronImpl` is the broadcast product of `a`, reshaped with axes of length one inserted after each of
its (padded) axes, and `b`, reshaped with axes of length one inserted before each of its (padded)
axes, reshaped to the products of the padded shapes. -/
theorem kronImpl_eq [Mul α] (a b : NDArray α) :
    a.kronImpl b =
      (zipWith (· * ·)
        (a.reshape (interleaveShapes (padLeft a.shape (Nat.max a.ndim b.ndim))
            (List.replicate (padLeft a.shape (Nat.max a.ndim b.ndim)).length 1))
          (by rw [size_interleaveShapes_ones, size_padLeft]))
        (b.reshape (interleaveShapes (List.replicate (padLeft b.shape (Nat.max a.ndim b.ndim)).length 1)
            (padLeft b.shape (Nat.max a.ndim b.ndim)))
          (by rw [size_interleaveShapes_ones_left, size_padLeft]))
        (interleaveShapes (padLeft a.shape (Nat.max a.ndim b.ndim))
          (padLeft b.shape (Nat.max a.ndim b.ndim)))
        (by rw [shape_reshape, shape_reshape]
            exact broadcastShapes_interleave (by simp only [length_padLeft, ndim]; lia))).reshape
      (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
        (padLeft b.shape (Nat.max a.ndim b.ndim)))
      (by rw [shape_zipWith]
          exact (size_interleaveShapes (by simp only [length_padLeft, ndim]; lia)).symm) := by
  have hl : (padLeft a.shape (Nat.max a.ndim b.ndim)).length =
      (padLeft b.shape (Nat.max a.ndim b.ndim)).length := by
    simp only [length_padLeft, ndim]; lia
  unfold kronImpl
  dsimp only
  split
  · rename_i r h
    have hr := h
    rw [shape_reshape, shape_reshape, broadcastShapes_interleave (by simpa using hl)] at hr
    cases hr
    have hs : Shape.size (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
        (padLeft b.shape (Nat.max a.ndim b.ndim))) = Shape.size (interleaveShapes
          (padLeft a.shape (Nat.max a.ndim b.ndim)) (padLeft b.shape (Nat.max a.ndim b.ndim))) :=
      (size_interleaveShapes hl).symm
    simp only [shape_zipWith, hs, ↓reduceDIte]
  · rename_i h
    rw [shape_reshape, shape_reshape, broadcastShapes_interleave (by simpa using hl)] at h
    cases h

/-- The entries of `kronImpl`: those of the specification `kron`. -/
theorem getElem_kronImpl [Mul α] (a b : NDArray α) (j : List Nat) (hj : InBounds j (a.kronImpl b).shape) :
    (a.kronImpl b)[j] =
      a[(List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
          (Nat.max a.ndim b.ndim - a.ndim)]'(inBounds_kron_left (s := a.shape) (t := b.shape) (n := Nat.max a.ndim b.ndim)
            (by simp only [ndim]; lia) (by simp only [ndim]; lia) (by simpa using hj)) *
        b[(List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).drop
          (Nat.max a.ndim b.ndim - b.ndim)]'(inBounds_kron_right (s := a.shape) (t := b.shape) (n := Nat.max a.ndim b.ndim)
            (by simp only [ndim]; lia) (by simp only [ndim]; lia) (by simpa using hj)) := by
  have hj' : InBounds j (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim))) := by simpa using hj
  have hl : (padLeft a.shape (Nat.max a.ndim b.ndim)).length =
      (padLeft b.shape (Nat.max a.ndim b.ndim)).length := by
    simp only [length_padLeft, ndim]; lia
  have hq := inBounds_zipWith_div hl hj'
  have hr := inBounds_zipWith_mod_right hl hj'
  have hql : (List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).length =
      (padLeft a.shape (Nat.max a.ndim b.ndim)).length := hq.length_eq
  have hrl : (List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))).length =
      (padLeft b.shape (Nat.max a.ndim b.ndim)).length := hr.length_eq
  -- The multi-index of the broadcast product: the quotients and the remainders, interleaved.
  have hidx : unflattenIndex (interleaveShapes (padLeft a.shape (Nat.max a.ndim b.ndim))
      (padLeft b.shape (Nat.max a.ndim b.ndim)))
      (flatIndex (List.zipWith (· * ·) (padLeft a.shape (Nat.max a.ndim b.ndim))
        (padLeft b.shape (Nat.max a.ndim b.ndim))) j) =
      interleaveShapes (List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim)))
        (List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim))) := by
    rw [← flatIndex_interleaveShapes_divMod hl hj']
    exact unflattenIndex_flatIndex (inBounds_interleaveShapes hq hr hl)
  rw [getElem_of_eq (kronImpl_eq a b), getElem_reshape]
  rw [getElem_zipWith, getElem_reshape, getElem_reshape]
  congr 1
  · apply getElem_congr
    have hlen : (interleaveShapes (List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim)))
        (List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim)))).length =
        (interleaveShapes (padLeft a.shape (Nat.max a.ndim b.ndim))
          (List.replicate (padLeft a.shape (Nat.max a.ndim b.ndim)).length 1)).length := by
      rw [length_interleaveShapes (by rw [hql, hrl, hl]), length_interleaveShapes (by simp), hql]
    simp only [shape_reshape, shape_zipWith, broadcastIndex, hidx]
    rw [hlen, Nat.sub_self, List.drop_zero, broadcastIndexAux_interleaveShapes_ones hq (by rw [hrl, hl]),
      flatIndex_interleaveShapes_ones hql, flatIndex_padLeft hq,
      unflattenIndex_flatIndex hq.drop_padLeft]
    rfl
  · apply getElem_congr
    have hlen : (interleaveShapes (List.zipWith (· / ·) j (padLeft b.shape (Nat.max a.ndim b.ndim)))
        (List.zipWith (· % ·) j (padLeft b.shape (Nat.max a.ndim b.ndim)))).length =
        (interleaveShapes (List.replicate (padLeft b.shape (Nat.max a.ndim b.ndim)).length 1)
          (padLeft b.shape (Nat.max a.ndim b.ndim))).length := by
      rw [length_interleaveShapes (by rw [hql, hrl, hl]), length_interleaveShapes (by simp), hql, hl,
        List.length_replicate]
    simp only [shape_reshape, shape_zipWith, broadcastIndex, hidx]
    rw [hlen, Nat.sub_self, List.drop_zero, broadcastIndexAux_ones_interleaveShapes hr (by rw [hql, hl]),
      flatIndex_ones_interleaveShapes hrl, flatIndex_padLeft hr,
      unflattenIndex_flatIndex hr.drop_padLeft]
    rfl

/-- The code of `kron` computes `kron`. -/
@[csimp] theorem kron_eq_kronImpl : @kron = @kronImpl := by
  funext α _ _ a b
  apply NDArray.ext (by rw [shape_kronImpl]; rfl)
  intro j _ hj
  rw [getElem_kronImpl]
  exact getElem_ofFn ..

end NDArray

end Numeric
