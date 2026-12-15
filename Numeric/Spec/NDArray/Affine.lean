/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Affine
import all Numeric.NDArray.Affine
public import Numeric.Spec.NDArray.Basic

/-!
# Properties of `Numeric.NDArray.Affine`

The theorems about the definitions of `Numeric.NDArray.Affine`: the shapes and the entries of their
results, when they succeed, and their other properties. The definitions, and the lemmas
their code needs, are in `Numeric.NDArray.Affine`.
-/

public section


namespace Numeric

open Shape

namespace NDArray

universe u v

variable {α : Type u} [Storage α]

theorem foldAffine_eq {β : Type v} (a : NDArray α) (t : Shape) (o : Int) (st : List Int)
    (hst : st.length = t.length) (h : AffineValid a t o st) (op : β → α → β) (init : β) :
    a.foldAffine t o st hst h op init = (a.gatherAffine t o st hst h).foldl op init := by
  unfold foldAffine
  split
  · rfl
  · rename_i ht
    rw [foldl_eq]
    unfold gatherAffine
    simp only [ht, ↓reduceDIte]
    unfold NDArray.toArray
    rw [Storage.toArray_ofFn2]
    exact Storage.fold_rows_eq_foldl_ofFn op _ _ (affineRow a t o st hst h ht)
      (fun r l hl => Storage.get a.buf (r.val.at l) (r.property l hl)) init

end NDArray

end Numeric
