/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.Fold
public import Numeric.NDArray.Fiber
import all Numeric.NDArray.Fiber
import all Numeric.NDArray.Fiber.Impl
public import Numeric.Properties.Storage.Reduce
public import Numeric.Properties.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Manipulation

/-!
# Properties of `Numeric.NDArray.Fiber`

* `shape_fiber`, `getElem_fiber`: the entry of the fiber of `j` at `k` is the entry of `a` at
  `interleave m j k`; `fiber_all_true`: when every axis is reduced, the only fiber is `a`.
* `getElem_toArray_fiber_block`: along a block of axes, the entries of a fiber are entries of the
  buffer of `a` at an affine position.
* `getElem_reduceBlockWith`: the entry of `reduceBlockWith` at `j` folds the fiber of `j`.
-/

public section

universe u v w

namespace Numeric

open Shape

/-! ### Blocks of axes -/

theorem reducedShape_replicate_false : ∀ {d : Nat} {s : Shape},
    reducedShape (List.replicate d false) s = []
  | 0, s => by cases s <;> rfl
  | _ + 1, [] => rfl
  | d + 1, n :: s => by rw [List.replicate_succ, reducedShape, reducedShape_replicate_false]

theorem reducedShape_blockMask : ∀ {p c d : Nat} {s : Shape}, p + c + d = s.length →
    reducedShape (blockMask p c d) s = (s.drop p).take c
  | 0, 0, d, s, _ => by rw [blockMask_zero_zero, reducedShape_replicate_false]; simp
  | 0, c + 1, d, n :: s, h => by
    rw [blockMask_zero_succ, reducedShape, reducedShape_blockMask (p := 0) (by simp at h; lia)]
    simp
  | p + 1, c, d, n :: s, h => by
    rw [blockMask_succ_left, reducedShape, reducedShape_blockMask (by simp at h; lia)]
    simp
  | 0, _ + 1, _, [], h => by simp at h
  | _ + 1, _, _, [], h => by simp at h

theorem interleave_replicate_false : ∀ {d : Nat} {j : List Nat}, j.length = d →
    interleave (List.replicate d false) j [] = j
  | 0, [], _ => rfl
  | d + 1, x :: j, h => by
    rw [List.replicate_succ, interleave, interleave_replicate_false (by simpa using h)]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem interleave_blockMask : ∀ {p c d : Nat} {j k : List Nat}, j.length = p + d →
    k.length = c → interleave (blockMask p c d) j k = j.take p ++ k ++ j.drop p
  | 0, 0, d, j, [], hj, _ => by rw [blockMask_zero_zero, interleave_replicate_false (by lia)]; simp
  | 0, c + 1, d, j, x :: k, hj, hk => by
    rw [blockMask_zero_succ, interleave, interleave_blockMask (p := 0) hj (by simpa using hk)]
    simp
  | p + 1, c, d, x :: j, k, hj, hk => by
    rw [blockMask_succ_left, interleave, interleave_blockMask (by simp at hj; lia) hk]
    simp
  | 0, 0, _, _, _ :: _, _, hk => by simp at hk
  | 0, _ + 1, _, _, [], _, hk => by simp at hk
  | _ + 1, _, _, [], _, hj, _ => by simp at hj; lia

theorem dropMasked_replicate_false : ∀ {d : Nat} {j : List Nat}, j.length = d →
    dropMasked (List.replicate d false) j = j
  | 0, [], _ => rfl
  | d + 1, x :: j, h => by
    rw [List.replicate_succ, dropMasked, dropMasked_replicate_false (by simpa using h)]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h

theorem dropMasked_blockMask : ∀ {p c d : Nat} {j : List Nat}, j.length = p + c + d →
    dropMasked (blockMask p c d) j = j.take p ++ j.drop (p + c)
  | 0, 0, d, j, h => by rw [blockMask_zero_zero, dropMasked_replicate_false (by lia)]; simp
  | 0, c + 1, d, x :: j, h => by
    rw [blockMask_zero_succ, dropMasked, dropMasked_blockMask (p := 0) (by simp at h; lia)]
    simp
  | p + 1, c, d, x :: j, h => by
    rw [blockMask_succ_left, dropMasked, dropMasked_blockMask (by simp at h; lia)]
    simp [show p + 1 + c = p + c + 1 by lia]
  | 0, _ + 1, _, [], h => by simp at h; lia
  | _ + 1, _, _, [], h => by simp at h; lia

theorem flatIndex_block (s : Shape) (p c : Nat) {x k z : List Nat} (hx : x.length = p)
    (hk : k.length = ((s.drop p).take c).length) (hp : p ≤ s.length) :
    flatIndex s (x ++ k ++ z) =
      (flatIndex (s.take p) x * size ((s.drop p).take c) + flatIndex ((s.drop p).take c) k) *
        size (s.drop (p + c)) + flatIndex (s.drop (p + c)) z := by
  conv => lhs; arg 1; rw [eq_append_block s p c]
  rw [flatIndex_append (by simp [hx, hk]; lia), flatIndex_append (by simp [hx]; lia)]

theorem inBounds_take_drop {j : List Nat} {A B : Shape} {p : Nat} (hp : A.length = p)
    (h : InBounds j (A ++ B)) : InBounds (j.take p) A ∧ InBounds (j.drop p) B := by
  have hl := h.length_eq
  simp only [List.length_append] at hl
  rw [← List.take_append_drop p j] at h
  have e : (j.take p).length = A.length := by simp; lia
  exact ⟨h.append_left e, h.append_right e⟩

theorem flatIndex_zero_of_inBounds_replicate_one {c : Nat} {y : List Nat}
    (h : InBounds y (List.replicate c 1)) : flatIndex (List.replicate c 1) y = 0 := by
  have := flatIndex_lt h
  rw [size_replicate_one] at this
  lia

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

@[simp] theorem shape_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) : (a.fiber m hm j hj).shape = reducedShape m a.shape := by
  simp [fiber]

@[simp] theorem getElem_fiber (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) (k : List Nat)
    (hk : InBounds k (a.fiber m hm j hj).shape) :
    (a.fiber m hm j hj)[k] = a[interleave m j k]'(inBounds_interleave hm hj (by simpa using hk)) :=
  getElem_gather ..

theorem keptShape_all_true : {m : List Bool} → {s : Shape} → m.all id = true → keptShape m s = []
  | [], _, _ => by simp [keptShape]
  | true :: m, _ :: s, h => by simp only [keptShape]; exact keptShape_all_true (by simpa using h)
  | true :: _, [], _ => by simp [keptShape]
  | false :: _, _, h => by simp at h

theorem reducedShape_all_true : {m : List Bool} → {s : Shape} → m.length = s.length →
    m.all id = true → reducedShape m s = s
  | [], [], _, _ => rfl
  | true :: m, _ :: s, hl, h => by
    simp only [reducedShape, List.cons.injEq, true_and]
    exact reducedShape_all_true (by simpa using hl) (by simpa using h)
  | false :: _, _, _, h => by simp at h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem interleave_all_true : {m : List Bool} → {k : List Nat} → m.all id = true →
    k.length = m.length → interleave m [] k = k
  | [], [], _, _ => rfl
  | true :: m, k :: ks, h, hl => by
    simp only [interleave, List.cons.injEq, true_and]
    exact interleave_all_true (by simpa using h) (by simpa using hl)
  | false :: _, _, h, _ => by simp at h
  | true :: _, [], _, hl => by simp at hl
  | [], _ :: _, _, hl => by simp at hl

/-- When every axis is reduced, the fiber of the only output index is the array itself. -/
theorem fiber_all_true (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (h : m.all id = true)
    (hj : InBounds [] (keptShape m a.shape)) : a.fiber m hm [] hj = a := by
  refine NDArray.ext (by rw [shape_fiber]; exact reducedShape_all_true hm h) fun k hk hk' => ?_
  rw [getElem_fiber]
  exact getElem_congr (interleave_all_true h (by rw [hk'.length_eq, hm]; rfl)) _

theorem fiber_congr (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) {j j' : List Nat}
    (h : j = j') (hj : InBounds j (keptShape m a.shape)) :
    a.fiber m hm j hj = a.fiber m hm j' (h ▸ hj) := by
  subst h; rfl

/-- The position of an output entry of a reduction along a block: `o * inner + i`, where `o` and
`i` are the positions of its coordinates before and after the block. -/
theorem flatIndex_reduceShape_block {m : List Bool} {s : Shape} {p c : Nat}
    (hm : m.length = s.length) (hb : m = blockMask p c (m.length - p - c)) {keepdims : Bool}
    {j : List Nat} (hj : InBounds j (reduceShape m s keepdims)) :
    flatIndex (reduceShape m s keepdims) j =
      flatIndex (s.take p) ((reduceKept m keepdims j).take p) * blockInner s p c +
        flatIndex (s.drop (p + c)) ((reduceKept m keepdims j).drop p) := by
  have hl := le_length_of_eq_blockMask hb
  unfold reduceShape reduceKept at *
  split
  · rename_i hk
    simp only [hk, ↓reduceIte] at hj
    rw [hb] at hj ⊢
    rw [keepdimsShape_blockMask (by lia)] at hj ⊢
    have hlen := hj.length_eq
    simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop] at hlen
    rw [dropMasked_blockMask (by lia)]
    have hsplit := eq_append_block j p c
    conv => lhs; arg 2; rw [hsplit]
    have hj' := hj
    rw [hsplit] at hj'
    have h1 : (j.take p).length = (s.take p).length := by simp; lia
    have h2 : ((j.drop p).take c).length = (List.replicate c 1).length := by simp; lia
    have hB := (hj'.append_left (by simp [h1, h2])).append_right h1
    rw [flatIndex_append (by simp [h1, h2]), flatIndex_append h1,
      flatIndex_zero_of_inBounds_replicate_one hB, size_replicate_one, Nat.mul_one, Nat.add_zero]
    have hp : (j.take p).length = p := by simp; lia
    rw [List.take_left' hp, List.drop_left' hp]
    rfl
  · rename_i hk
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at hj ⊢
    rw [hb] at hj
    rw [keptShape_blockMask (by lia)] at hj
    have hlen := hj.length_eq
    simp only [List.length_append, List.length_take, List.length_drop] at hlen
    rw [hb, keptShape_blockMask (by lia)]
    conv => lhs; arg 2; rw [← List.take_append_drop p j]
    rw [flatIndex_append (by simp; lia)]
    rfl

/-- The entries of a fiber along a block of axes: entry `r` of the fiber of `j` is entry
`(o * n + r) * inner + i` of `a`, where `o` and `i` are the positions of the coordinates of `j`
before and after the block. -/
theorem getElem_toArray_fiber_block (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) (r : Nat) (hr : r < (a.fiber m hm j hj).toArray.size) :
    (a.fiber m hm j hj).toArray[r] =
      a.toArray[(flatIndex (a.shape.take p) (j.take p) * blockMid a.shape p c + r) *
        blockInner a.shape p c + flatIndex (a.shape.drop (p + c)) (j.drop p)]'(by
          have hl := le_length_of_eq_blockMask hb
          have hm' : m.length = a.shape.length := hm
          have hj' := hj
          rw [hb, keptShape_blockMask (by lia)] at hj'
          have h12 := inBounds_take_drop (p := p) (by rw [List.length_take]; lia) hj'
          have h1 := flatIndex_lt h12.1
          have h2 := flatIndex_lt h12.2
          rw [size_toArray, size_eq_block a.shape p c]
          have hr' : r < blockMid a.shape p c := by
            rw [size_toArray, shape_fiber, hb, reducedShape_blockMask (by lia)] at hr
            exact hr
          exact Nat.mul_add_mul_add_lt_mul_mul h1 hr' h2) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hr' : r < Shape.size (reducedShape m a.shape) := by
    rw [size_toArray, shape_fiber] at hr
    exact hr
  rw [getElem_toArray, getElem_fiber, getElem_eq_toArray]
  have hk : InBounds (unflattenIndex (reducedShape m a.shape) r) (reducedShape m a.shape) :=
    inBounds_unflattenIndex hr'
  have hj' := hj
  rw [hb, keptShape_blockMask (by lia)] at hj'
  have hlen := hj'.length_eq
  simp only [List.length_append, List.length_take, List.length_drop] at hlen
  have hred : reducedShape m a.shape = (a.shape.drop p).take c := by
    rw [hb, reducedShape_blockMask (by lia)]
  have hi : ∀ k : List Nat, k.length = c → interleave m j k = j.take p ++ k ++ j.drop p := by
    intro k hk
    rw [hb]
    exact interleave_blockMask (by lia) hk
  have hkc : (unflattenIndex (reducedShape m a.shape) r).length = c := by
    rw [hk.length_eq, hred, List.length_take, List.length_drop]
    lia
  have e : flatIndex a.shape (interleave m j (unflattenIndex (a.fiber m hm j hj).shape r)) =
      (flatIndex (a.shape.take p) (j.take p) * blockMid a.shape p c + r) *
        blockInner a.shape p c + flatIndex (a.shape.drop (p + c)) (j.drop p) := by
    rw [shape_fiber, hi _ hkc]
    have := flatIndex_block a.shape p c (x := j.take p) (z := j.drop p)
      (k := unflattenIndex (reducedShape m a.shape) r) (by rw [List.length_take]; lia)
      (by rw [hkc, List.length_take, List.length_drop]; lia) (by lia)
    rw [this, ← hred, flatIndex_unflattenIndex hr', hred]
    rfl
  simp only [e]

/-- `reduceBlockWith` keeps the shape of the reduction. -/
@[simp] theorem shape_reduceBlockWith (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (r0 cnt : Nat)
    (hr : r0 + cnt ≤ blockMid a.shape p c) (out : Storage.Buf β)
    (hout : Storage.size out = blockOuter a.shape p * blockInner a.shape p c)
    (op : (q : Nat) → q < blockOuter a.shape p * blockInner a.shape p c → β → α → β) :
    (a.reduceBlockWith m hm keepdims p c hb r0 cnt hr out hout op).shape =
      reduceShape m a.shape keepdims := by
  rfl

theorem flatIndex_lt_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim) {p c : Nat}
    (hb : m = blockMask p c (m.length - p - c)) {keepdims : Bool} {j : List Nat}
    (hj : InBounds j (reduceShape m a.shape keepdims)) :
    flatIndex (reduceShape m a.shape keepdims) j < blockOuter a.shape p * blockInner a.shape p c := by
  rw [← size_reduceShape_block hm hb keepdims]
  exact flatIndex_lt hj

theorem lt_size_toArray_fiber_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) {j : List Nat}
    (hj : InBounds j (keptShape m a.shape)) {r : Nat} (hr : r < blockMid a.shape p c) :
    r < (a.fiber m hm j hj).toArray.size := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  rw [size_toArray, shape_fiber, hb, reducedShape_blockMask (by lia)]
  exact hr

theorem flatIndex_divmod_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) {keepdims : Bool} {j : List Nat}
    (hj : InBounds j (reduceShape m a.shape keepdims)) :
    flatIndex (reduceShape m a.shape keepdims) j / blockInner a.shape p c =
        flatIndex (a.shape.take p) ((reduceKept m keepdims j).take p) ∧
      flatIndex (reduceShape m a.shape keepdims) j % blockInner a.shape p c =
        flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p) := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  have hq := flatIndex_reduceShape_block hm' hb hj
  have hk := inBounds_reduceKept hj
  have hkept : keptShape m a.shape = a.shape.take p ++ a.shape.drop (p + c) := by
    rw [hb]; exact keptShape_blockMask (by lia)
  rw [hkept] at hk
  have hB : flatIndex (a.shape.drop (p + c)) ((reduceKept m keepdims j).drop p) <
      blockInner a.shape p c :=
    flatIndex_lt (inBounds_take_drop (p := p) (by rw [List.length_take]; lia) hk).2
  constructor
  · rw [hq, Nat.mul_comm, Nat.mul_add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) hB),
      Nat.div_eq_of_lt hB, Nat.add_zero]
  · rw [hq, Nat.mul_add_mod_of_lt hB]

/-- The entry of `reduceBlockWith` at `j`, at position `q` of the result, is the fold of `op q`
from `out[q]` over the entries `r0, …, r0 + cnt - 1` of the fiber of `j`. -/
theorem getElem_reduceBlockWith (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (r0 cnt : Nat)
    (hr : r0 + cnt ≤ blockMid a.shape p c) (out : Storage.Buf β)
    (hout : Storage.size out = blockOuter a.shape p * blockInner a.shape p c)
    (op : (q : Nat) → q < blockOuter a.shape p * blockInner a.shape p c → β → α → β)
    (j : List Nat) (hj : InBounds j (a.reduceBlockWith m hm keepdims p c hb r0 cnt hr out hout op).shape) :
    (a.reduceBlockWith m hm keepdims p c hb r0 cnt hr out hout op)[j] =
      Nat.fold cnt (fun r _ acc => op (flatIndex (reduceShape m a.shape keepdims) j)
          (flatIndex_lt_block hm hb (by simpa using hj)) acc
          ((a.fiber m hm (reduceKept m keepdims j) (inBounds_reduceKept (by simpa using hj))).toArray[r0 + r]'(
            lt_size_toArray_fiber_block hm hb _ (by lia))))
        ((Storage.toArray out)[flatIndex (reduceShape m a.shape keepdims) j]'(by
          rw [← Storage.size_eq, hout]; exact flatIndex_lt_block hm hb (by simpa using hj))) := by
  have hj' : InBounds j (reduceShape m a.shape keepdims) := by simpa using hj
  have hk := inBounds_reduceKept hj'
  obtain ⟨hdiv, hmod⟩ := flatIndex_divmod_block hm hb hj'
  rw [getElem_eq_toArray]
  simp only [reduceBlockWith, toArray, Storage.toArray_reduceBlock, Array.getElem_ofFn]
  congr 1
  funext r hr' acc
  congr 1
  have hf := getElem_toArray_fiber_block a m hm hb (reduceKept m keepdims j) hk (r0 + r)
    (lt_size_toArray_fiber_block hm hb _ (by lia))
  simp only [toArray] at hf
  rw [hf]
  simp only [hdiv, hmod]

theorem foldFirst_eq_fold (x : NDArray α) (f : α → α → α) (init : α) (n : Nat)
    (hn : x.toArray.size = n + 1) :
    x.foldFirst f init =
      Nat.fold n (fun i h acc => f acc (x.toArray[i + 1]'(by lia))) (x.toArray[0]'(by lia)) := by
  have hs : Storage.size x.buf = n + 1 := by rw [Storage.size_eq]; exact hn
  unfold foldFirst Storage.foldFirst
  simp only [hs, Nat.zero_lt_succ, ↓reduceDIte, ufold_eq_fold, Storage.get_eq']
  rw [Nat.fold_congr (show Storage.size x.buf - 1 = n by lia)]
  rfl

theorem size_toArray_fiber_block {a : NDArray α} {m : List Bool} (hm : m.length = a.ndim)
    {p c : Nat} (hb : m = blockMask p c (m.length - p - c)) {j : List Nat}
    (hj : InBounds j (keptShape m a.shape)) :
    (a.fiber m hm j hj).toArray.size = blockMid a.shape p c := by
  have hl := le_length_of_eq_blockMask hb
  have hm' : m.length = a.shape.length := hm
  rw [size_toArray, shape_fiber, hb, reducedShape_blockMask (by lia)]
  rfl

theorem foldFirst_eq_foldFirstList (f : α → α → α) (init : α) (a : NDArray α) :
    a.foldFirst f init = foldFirstList f init a.toList := by
  rw [foldFirst_eq]
  split <;> simp_all [foldFirstList]


end NDArray

end Numeric
