/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine.Impl
public import Numeric.Properties.NDArray.Affine.Impl

/-!
# Affine gathers

Many operations move entries around along an *affine* index map: the entry of the result at the
multi-index `j` is the entry of the input at the row-major position `o + dot j st`, for an offset `o`
and one stride per axis of the result. Transposes, broadcasts, slices and the fibers of reductions are
of this kind, as NumPy's strided views.

`gatherAffine` is the specification of such a result: an `ofFn` whose entry at `j` is the entry of
the input at `o + dot j st` (`getElem_gatherAffine`). Its code, `gatherAffineImpl` in
`Numeric.NDArray.Affine.Impl` (substituted by the `@[csimp]` theorem
`gatherAffine_eq_gatherAffineImpl`), builds it row by row (`gatherAffineRowsImpl`, the code of the
specification `gatherAffineRows`), with no multi-index computation: the start of each row comes from
an odometer over the outer axes (`Storage.affineOdo`), rows of stride `1` are copied as contiguous
blocks, and the other rows use one multiplication and one addition per entry. An operation uses it by
proving an affine certificate: the row-major position of its source entry, `flatIndex a.shape (g j)`,
is `o + dot j st` (`flatIndex_eq_dot` computes row-major positions as such a dot product).
`gatherCert` is this affine gather for an index map with an affine certificate; the code of the
other operations calls it.

The definitions that the specifications and the code share (`dot`, `cstrides`, `AffineValid`) are in
`Numeric.NDArray.Affine.Defs`; the buffer kernels of the other operations that copy entries around
(`Storage.appendSlice`, `Storage.gather3`, `Storage.concatRows`) are in `Numeric.NDArray.Affine.Impl`.
-/

@[expose] public section

namespace Numeric

open Shape

namespace NDArray

universe u

variable {α : Type u} [Storage α]

/-- `gatherAffine` to the shape `t' ++ [L]`, with strides `st' ++ [sL]`: the entry at `j` is the
entry of `a` at the row-major position `o + dot j st`. This is the specification; the code is
`gatherAffineRowsImpl` (`gatherAffineRows_eq_gatherAffineRowsImpl`). -/
noncomputable def gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (_ht : t = t' ++ [L]) (_hst : st = st' ++ [sL]) (_hlen : st'.length = t'.length) : NDArray α :=
  ofFn t fun j hj => a.toArray[(o + dot j st).toNat]'(h.toNat_lt hj)

/-- The code of `gatherAffineRows` computes `gatherAffineRows`. -/
@[csimp] theorem gatherAffineRows_eq_gatherAffineRowsImpl :
    @gatherAffineRows = @gatherAffineRowsImpl := by
  funext α _ a t o st h t' L st' sL ht hst hlen
  refine NDArray.ext (shape_gatherAffineRowsImpl a t o st h t' L st' sL ht hst hlen).symm fun j hj _ => ?_
  rw [getElem_gatherAffineRowsImpl]
  simp [gatherAffineRows]

theorem shape_gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).shape = t := rfl

theorem toArray_gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) :
    (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).toArray =
      Array.ofFn (fun k : Fin (Shape.size t' * L) =>
        a.toArray[(o + dot (unflattenIndex t' (k / L)) st' + (k % L : Nat) * sL).toNat]'(by
          rw [size_toArray]
          have := h.row ht hst hlen (Nat.div_lt_of_lt_mul' k.isLt) (Nat.mod_lt_of_lt_mul k.isLt)
          generalize ((k % L : Nat) : Int) * sL = m at *
          lia)) := by
  rw [gatherAffineRows_eq_gatherAffineRowsImpl]
  exact toArray_gatherAffineRowsImpl ..

theorem getElem_toArray_gatherAffineRows (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (h : AffineValid a t o st) (t' : Shape) (L : Nat) (st' : List Int) (sL : Int)
    (ht : t = t' ++ [L]) (hst : st = st' ++ [sL]) (hlen : st'.length = t'.length) {j' : List Nat}
    (hj' : InBounds j' t') {l : Nat} (hl : l < L)
    (hk : flatIndex t' j' * L + l < (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).toArray.size) :
    (a.gatherAffineRows t o st h t' L st' sL ht hst hlen).toArray[flatIndex t' j' * L + l] =
      a.toArray[(o + dot j' st' + l * sL).toNat]'(by
        rw [size_toArray]
        have := h.row ht hst hlen (flatIndex_lt hj') hl
        rw [unflattenIndex_flatIndex hj'] at this
        generalize (l : Int) * sL = m at *
        lia) := by
  have e1 : (flatIndex t' j' * L + l) / L = flatIndex t' j' := Nat.mul_add_div_of_lt hl
  have e2 : (flatIndex t' j' * L + l) % L = l := Nat.mul_add_mod_of_lt hl
  simp only [toArray_gatherAffineRows, Array.getElem_ofFn, e1, e2, unflattenIndex_flatIndex hj']

/-- The array of shape `t` whose entry at `j` is the entry of `a` at the row-major position
`o + dot j st`. This is the specification; the code is `gatherAffineImpl`
(`gatherAffine_eq_gatherAffineImpl`). -/
noncomputable def gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (_hst : st.length = t.length) (h : AffineValid a t o st) : NDArray α :=
  ofFn t fun j hj => a.toArray[(o + dot j st).toNat]'(h.toNat_lt hj)

/-- The code of `gatherAffine` computes `gatherAffine`. -/
@[csimp] theorem gatherAffine_eq_gatherAffineImpl : @gatherAffine = @gatherAffineImpl := by
  funext α _ a t o st hst h
  refine NDArray.ext (shape_gatherAffineImpl a t o st hst h).symm fun j hj _ => ?_
  rw [getElem_gatherAffineImpl]
  simp [gatherAffine]

@[simp] theorem shape_gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) :
    (a.gatherAffine t o st hst h).shape = t := rfl

/-- The entry of an affine gather at `j` is the entry of `a` at the row-major position
`o + dot j st`. -/
theorem getElem_gatherAffine (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (j : List Nat)
    (hj : InBounds j (a.gatherAffine t o st hst h).shape) :
    (a.gatherAffine t o st hst h)[j] =
      a.toArray[(o + dot j st).toNat]'(by
        rw [size_toArray]; have := h j (by simpa using hj); lia) := by
  simp [gatherAffine]

/-- An affine gather whose certificate holds: the entry at `j` is `a[g j]`. -/
theorem getElem_gatherAffine_of_cert (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) (j : List Nat)
    (hj : InBounds j (a.gatherAffine t o st hst h).shape) :
    (a.gatherAffine t o st hst h)[j] = a[g j]'(hg j (by simpa using hj)) := by
  have hj' : InBounds j t := by simpa using hj
  rw [getElem_gatherAffine, getElem_eq_toArray]
  congr 1
  have := hcert j hj'
  lia

/-- The array of shape `t` whose entry at `j` is `a[g j]`, for an index map `g` with an affine
certificate: it is an affine gather. -/
@[specialize] def gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) : NDArray α :=
  a.gatherAffine t o st hst (affineValid_of_cert a hg hcert)

@[simp] theorem shape_gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) :
    (a.gatherCert t g hg o st hst hcert).shape = t :=
  shape_gatherAffine ..

@[simp] theorem getElem_gatherCert (a : NDArray α) (t : Shape) (g : List Nat → List Nat)
    (hg : ∀ j, InBounds j t → InBounds (g j) a.shape) (o : Int) (st : List Int)
    (hst : st.length = t.length)
    (hcert : ∀ j, InBounds j t → (flatIndex a.shape (g j) : Int) = o + dot j st) (j : List Nat)
    (hj : InBounds j (a.gatherCert t g hg o st hst hcert).shape) :
    (a.gatherCert t g hg o st hst hcert)[j] = a[g j]'(hg j (by simpa using hj)) :=
  getElem_gatherAffine_of_cert a t o st hst _ g hg hcert j hj

end NDArray

end Numeric
