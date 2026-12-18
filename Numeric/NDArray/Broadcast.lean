/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Broadcast.Defs
public import Numeric.NDArray.Broadcast.Impl
public import Numeric.Properties.NDArray.Broadcast.Impl
public import Numeric.NDArray.Affine
public import Numeric.Properties.NDArray.Affine
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast.Impl

/-!
# Broadcasting

NumPy's broadcasting rules, as in the array API standard: two shapes are aligned on their last axes;
aligned axes must have the same length or one of them must have length `1`; missing leading axes
count as axes of length `1`.

* `BroadcastsTo s r`: an array of shape `s` can be broadcast to the shape `r`.
* `broadcastShapes s t`: the common shape of `s` and `t`, if there is one.
* `broadcastIndex s j`: the multi-index of the entry of an array of shape `s` that broadcasting
  places at the multi-index `j` of the larger shape.
* `NDArray.broadcastTo` and `NDArray.zipWith` broadcast arrays, and the arithmetic operators on
  arrays (`+`, `-`, `*`, `/`, …) are built on `zipWith`.

`broadcastTo`, `broadcastIfNeeded`, `zipWith` and `zipWithSame` are specifications, built with
`ofFn` from `broadcastIndex`. Their code is in `*Impl` twins, substituted by `@[csimp]` theorems:
an affine gather for `broadcastTo`, and for the zips the kernels `zipWithRows`, `zipWithIntoLeft`
and `zipWithIntoRight`, which read the broadcast arguments row by row without materializing them.
The `?` and `!` versions and the arithmetic operators are compositions of these specifications,
exposed so that the kernel evaluates them.

The shapes and the indices of broadcasting are in `Numeric.NDArray.Broadcast.Defs`, the twins and
the kernels in `Numeric.NDArray.Broadcast.Impl`, and the theorems about them in
`Numeric.Properties.NDArray.Broadcast.Impl`. This module imports them all.
-/

public section

universe u v w

namespace Numeric

/-! ### Arrays -/

namespace NDArray

variable {α : Type u} {β : Type v} {γ : Type w} [Storage α] [Storage β] [Storage γ]

/-- Broadcasts `a` to the shape `r`: the entry at `j` is the entry of `a` at
`broadcastIndex a.shape j`. This is the specification; the code is `broadcastToImpl`
(`broadcastTo_eq_broadcastToImpl`). -/
@[expose] noncomputable def broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    NDArray α :=
  ofFn r fun j hj => a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h hj)

/-- The code of `broadcastTo` computes `broadcastTo`. -/
@[csimp] theorem broadcastTo_eq_broadcastToImpl : @broadcastTo = @broadcastToImpl := by
  funext α _ a r h
  apply NDArray.ext (by simp only [broadcastTo, broadcastToImpl, shape_ofFn, shape_gatherCert])
  intro j _ _
  simp only [broadcastTo, broadcastToImpl, getElem_ofFn]
  exact (getElem_gatherCert ..).symm

@[simp] theorem shape_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastTo r h).shape = r := by
  rfl

@[simp] theorem getElem_broadcastTo (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastTo r h).shape) :
    (a.broadcastTo r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) :=
  getElem_ofFn ..

/-- Broadcasts `a` to the shape `r`: `broadcastTo`. This is the specification; the code is
`broadcastIfNeededImpl` (`broadcastIfNeeded_eq_broadcastIfNeededImpl`), which returns `a` itself if
it already has the shape `r`. -/
@[expose] noncomputable def broadcastIfNeeded (a : NDArray α) (r : Shape)
    (h : BroadcastsTo a.shape r) : NDArray α :=
  a.broadcastTo r h

/-- The code of `broadcastIfNeeded` computes `broadcastIfNeeded`. -/
@[csimp] theorem broadcastIfNeeded_eq_broadcastIfNeededImpl :
    @broadcastIfNeeded = @broadcastIfNeededImpl := by
  funext α _ a r h
  unfold broadcastIfNeeded broadcastIfNeededImpl
  split
  · rename_i hr
    apply NDArray.ext (by simp [hr])
    intro j hj _
    rw [getElem_broadcastTo]
    exact getElem_congr (broadcastIndex_self (by simpa [hr] using hj)) _
  · rw [broadcastTo_eq_broadcastToImpl]

@[simp] theorem shape_broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r) :
    (a.broadcastIfNeeded r h).shape = r := by
  rfl

@[simp] theorem getElem_broadcastIfNeeded (a : NDArray α) (r : Shape) (h : BroadcastsTo a.shape r)
    (j : List Nat) (hj : InBounds j (a.broadcastIfNeeded r h).shape) :
    (a.broadcastIfNeeded r h)[j] =
      a[broadcastIndex a.shape j]'(inBounds_broadcastIndex h (by simpa using hj)) :=
  getElem_ofFn ..

/-- Broadcasts `a` to the shape `r`, if its shape allows it. -/
@[expose] def broadcastTo? (a : NDArray α) (r : Shape) : Option (NDArray α) :=
  if h : BroadcastsTo a.shape r then some (a.broadcastTo r h) else none

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape `r`: the entry
at `j` is `f` of the entries of `a` and `b` at `broadcastIndex a.shape j` and
`broadcastIndex b.shape j`. This is the specification; the code is `zipWithImpl`
(`zipWith_eq_zipWithImpl`). -/
@[expose] noncomputable def zipWith (f : α → β → γ) (a : NDArray α) (b : NDArray β) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray γ :=
  ofFn r fun j hj =>
    f (a[broadcastIndex a.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).1 hj))
      (b[broadcastIndex b.shape j]'(inBounds_broadcastIndex (broadcastsTo_of_broadcastShapes h).2 hj))

/-- The code of `zipWith` computes `zipWith`. -/
@[csimp] theorem zipWith_eq_zipWithImpl : @zipWith = @zipWithImpl := by
  funext α β γ _ _ _ f a b r h
  apply NDArray.ext (by rw [shape_zipWithImpl]; rfl)
  intro j _ _
  rw [getElem_zipWithImpl]
  exact getElem_ofFn ..

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape, or returns
`none` if their shapes do not broadcast together. -/
@[expose, specialize] def zipWith? (f : α → β → γ) (a : NDArray α) (b : NDArray β) : Option (NDArray γ) :=
  match h : broadcastShapes a.shape b.shape with
  | some r => some (zipWith f a b r h)
  | none => none

/-- Combines `a` and `b` entry by entry, after broadcasting them to their common shape. Panics if
their shapes do not broadcast together. -/
@[expose, specialize] def zipWith! (f : α → β → γ) (a : NDArray α) (b : NDArray β) : NDArray γ :=
  match h : broadcastShapes a.shape b.shape with
  | some r => zipWith f a b r h
  | none => panic! s!"shapes {a.shape} and {b.shape} do not broadcast together"

/-- `zipWith` for functions whose result has the type of their arguments: `zipWith` itself
(`zipWithSame_eq`). This is the specification; the code is `zipWithSameImpl`
(`zipWithSame_eq_zipWithSameImpl`). -/
@[expose] noncomputable def zipWithSame (f : α → α → α) (a b : NDArray α) (r : Shape)
    (h : broadcastShapes a.shape b.shape = some r) : NDArray α :=
  zipWith f a b r h

/-- The code of `zipWithSame` computes `zipWithSame`. -/
@[csimp] theorem zipWithSame_eq_zipWithSameImpl : @zipWithSame = @zipWithSameImpl := by
  funext α _ f a b r h
  unfold zipWithSame zipWithSameImpl
  split
  · rename_i hs
    rw [zipWith_eq_zipWithImpl]
    unfold zipWithImpl
    simp only [hs, ↓reduceDIte]
    rfl
  · split
    · rw [zipWith_eq_zipWithImpl]
    · rename_i hs hr
      split
      · rename_i har
        apply NDArray.ext (by simp [zipWith])
        intro j h₁ h₂
        rw [getElem_zipWithIntoLeft]
        simp only [zipWith, getElem_ofFn]
        congr 1
        have hj : InBounds j a.shape := by rw [har]; simpa [zipWith] using h₁
        exact getElem_congr (broadcastIndex_self hj) _
      · split
        · rename_i hbr
          apply NDArray.ext (by simp [zipWith])
          intro j h₁ h₂
          rw [getElem_zipWithIntoRight]
          simp only [zipWith, getElem_ofFn]
          congr 1
          have hj : InBounds j b.shape := by rw [hbr]; simpa [zipWith] using h₁
          exact getElem_congr (broadcastIndex_self hj) _
        · apply NDArray.ext (by simp [zipWith])
          intro j h₁ h₂
          rw [getElem_zipWithRows]
          simp only [zipWith, getElem_ofFn]

/-- `zipWith?` for functions whose result has the type of their arguments (`zipWithSame?_eq`), in
place when it can. -/
@[expose, specialize] def zipWithSame? (f : α → α → α) (a b : NDArray α) : Option (NDArray α) :=
  match h : broadcastShapes a.shape b.shape with
  | some r => some (zipWithSame f a b r h)
  | none => none

/-- `zipWith!` for functions whose result has the type of their arguments (`zipWithSame!_eq`), in
place when it can. -/
@[expose, specialize] def zipWithSame! (f : α → α → α) (a b : NDArray α) : NDArray α :=
  match h : broadcastShapes a.shape b.shape with
  | some r => zipWithSame f a b r h
  | none => panic! s!"shapes {a.shape} and {b.shape} do not broadcast together"

/-! ### Arithmetic

The arithmetic operators broadcast their arguments, as in NumPy. A numeral or a scientific literal
denotes a 0-dimensional array, which broadcasts to any shape: `a + 1` adds `1` to every entry. -/

instance {n : Nat} [OfNat α n] : OfNat (NDArray α) n := ⟨scalar (OfNat.ofNat n)⟩

instance [OfScientific α] : OfScientific (NDArray α) := ⟨fun m s e => scalar (OfScientific.ofScientific m s e)⟩

instance [Add α] : Add (NDArray α) := ⟨zipWithSame! (· + ·)⟩

instance [Sub α] : Sub (NDArray α) := ⟨zipWithSame! (· - ·)⟩

instance [Mul α] : Mul (NDArray α) := ⟨zipWithSame! (· * ·)⟩

instance [Div α] : Div (NDArray α) := ⟨zipWithSame! (· / ·)⟩

instance [Mod α] : Mod (NDArray α) := ⟨zipWithSame! (· % ·)⟩

instance [Pow α α] : Pow (NDArray α) (NDArray α) := ⟨zipWithSame! (· ^ ·)⟩

instance [Neg α] : Neg (NDArray α) := ⟨mapSame (- ·)⟩

end NDArray

end Numeric
