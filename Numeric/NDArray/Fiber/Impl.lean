/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Fiber.Defs
public import Numeric.Storage.Reduce
public import Numeric.NDArray.Manipulation
import all Numeric.NDArray.Affine
import all Numeric.Storage.Reduce
import all Numeric.NDArray.Manipulation

/-!
# The code of the fibers

`fiberImpl` computes `NDArray.fiber` (`Numeric.NDArray.Fiber`, where the `@[csimp]` theorem
`fiber_eq_fiberImpl` substitutes it): it reads the entries at affine positions of the buffer of `a`.

When the reduced axes are consecutive (`blockMask`), the entries of `a` form `outer` blocks of `n`
slices of `inner` entries, and the fiber of the output entry `o * inner + i` is the entry `i` of
the slices of block `o`: the kernel `reduceBlockWith` reduces the fibers with
`Storage.reduceBlock`, reading the buffer of `a` in order, without building them, from an initial
buffer such as the first slices of the blocks (`firstSlices`). Their properties are in
`Numeric.Properties.NDArray.Fiber`.
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-- `fiber` as an affine gather: the position of the entry at `k` is
`dot j keptStrides + dot k reducedStrides` (`dot_interleave`). -/
@[specialize] def fiberImpl (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (j : List Nat) (hj : InBounds j (keptShape m a.shape)) : NDArray α :=
  a.gatherCert (reducedShape m a.shape) (interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    (dot j (keptStrides m (cstrides a.shape))) (reducedStrides m (cstrides a.shape))
    (length_reducedStrides hm (length_cstrides _)) fun _ hk => by
      rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

theorem fiber_affineValid (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim) (j : List Nat)
    (hj : InBounds j (keptShape m a.shape)) :
    AffineValid a (reducedShape m a.shape) (dot j (keptStrides m (cstrides a.shape)))
      (reducedStrides m (cstrides a.shape)) :=
  affineValid_of_cert a (g := interleave m j) (fun _ hk => inBounds_interleave hm hj hk)
    fun _ hk => by rw [flatIndex_eq_dot, dot_interleave hm (length_cstrides _) hj hk]

theorem Storage.size_reduceBlock {α : Type u} {β : Type v} [Storage α] [Storage β]
    (outer n inner r0 cnt : Nat) (op : (q : Nat) → q < outer * inner → β → α → β)
    (b : Storage.Buf α) (hr : r0 + cnt ≤ n) (hb : outer * n * inner ≤ Storage.size b)
    (out : Storage.Buf β) (hout : Storage.size out = outer * inner) :
    Storage.size (Storage.reduceBlock outer n inner r0 cnt op b hr hb out hout) = outer * inner := by
  unfold Storage.reduceBlock
  split
  · exact Subtype.property (p := fun c => Storage.size c = outer * inner) _
  · exact Subtype.property (p := fun c => Storage.size c = outer * inner) _

/-- A reduction of `a` along the block of axes `p ≤ k < p + c` (`hb`), computed in place in `out`
with `Storage.reduceBlock`: the entry at position `q` of the result is the fold of `op q`, from
`out[q]`, over the entries `r0, …, r0 + cnt - 1` of the fiber of the entry
(`getElem_reduceBlockWith`). -/
@[specialize] def reduceBlockWith (a : NDArray α) (m : List Bool) (hm : m.length = a.ndim)
    (keepdims : Bool) (p c : Nat) (hb : m = blockMask p c (m.length - p - c)) (r0 cnt : Nat)
    (hr : r0 + cnt ≤ blockMid a.shape p c) (out : Storage.Buf β)
    (hout : Storage.size out = blockOuter a.shape p * blockInner a.shape p c)
    (op : (q : Nat) → q < blockOuter a.shape p * blockInner a.shape p c → β → α → β) :
    NDArray β where
  shape := reduceShape m a.shape keepdims
  buf := Storage.reduceBlock (blockOuter a.shape p) (blockMid a.shape p c) (blockInner a.shape p c)
    r0 cnt op a.buf hr (by rw [a.size_buf, ← size_eq_block]; exact Nat.le_refl _) out hout
  size_buf := by
    rw [Storage.size_reduceBlock, size_reduceShape_block hm hb]

/-- The first slice of every block of `a` along the axes `p ≤ k < p + c`: the starting points of
the reductions without initial value. -/
@[inline] def firstSlices (a : NDArray α) (p c : Nat) (hn : 0 < blockMid a.shape p c) :
    Storage.Buf α :=
  Storage.ofFn2 (blockOuter a.shape p) (blockInner a.shape p c)
    (fun o ho => (⟨o * blockMid a.shape p c * blockInner a.shape p c, by
      have := Nat.mul_add_mul_add_le_mul_mul (inner := blockInner a.shape p c) ho hn
      rw [a.size_buf, size_eq_block]
      simpa [Nat.add_zero] using this⟩ :
        {x : Nat // x + blockInner a.shape p c ≤ Storage.size a.buf}))
    fun x i hi => Storage.get a.buf (x.1 + i) (by have := x.2; lia)

theorem size_firstSlices (a : NDArray α) (p c : Nat) (hn : 0 < blockMid a.shape p c) :
    Storage.size (a.firstSlices p c hn) = blockOuter a.shape p * blockInner a.shape p c := by
  simp [firstSlices, Storage.size_eq]

end NDArray

end Numeric
