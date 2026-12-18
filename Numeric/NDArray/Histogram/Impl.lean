/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.Cast
public import Numeric.NDArray.Basic
public import Numeric.Storage.All
public import Numeric.NDArray.Histogram.Defs

/-!
# The code of `bincount` and `histogram`

The twins of the specifications `bincount?`, `bincountWeights?`, `histogram?`, `histogramInt?` and
`histogramWeighted?` of `Numeric.NDArray.Histogram`, which the `@[csimp]` theorems there substitute
in compiled code. Instead of lists of entries, they read the buffers in place:

* `bincount` reads `x` three times: whether every value is non-negative (`binsNonneg`, stopping at
  the first negative one), the number of bins (`binsLength`), and the counts (`binCountsBuf`) or the
  sums of the weights (`binWeightsBuf`), added in place into a buffer of the result's type
  (`Storage.modifyBuf`), unboxed for `float64`;
* `histogram` counts the entries in the range in one pass (`histCountsBuf`), or adds their weights
  by blocks of `65536` entries (`histWeightsBuf`), after the outer edges (`histOuterFloat`,
  `histOuterInt`) and the edges (`histEdges`) of `Numeric.NDArray.Histogram.Defs`.

`histogramImpl?` and `histogramWeightedImpl?` take no argument to specialize on: compiled in this
module, they would call their loops unspecialized, reading every entry through the instance of
`Storage Float`. They and their loops are `@[inline]`, so that the loops are specialized where they
are called.
-/

public section

universe u

namespace Numeric

namespace Storage

variable {α : Type u} [Storage α]

/-- Replaces the entry at position `k` by `f` of it, in place when the buffer is not shared; nothing
happens past the end, as for `Array.modify`. -/
@[inline] def modifyBuf (b : Buf α) (k : Nat) (f : α → α) : Buf α :=
  if h : k < size b then set b k (f (get b k h)) h else b

theorem size_modifyBuf (b : Buf α) (k : Nat) (f : α → α) : size (modifyBuf b k f) = size b := by
  unfold modifyBuf; split <;> simp

end Storage

namespace NDArray

variable {α : Type} [Storage α]

/-- The value of an entry of `bincount`: converted to `int64` as NumPy does. -/
@[inline] def binInt [AsType α Int64] (v : α) : Int := (AsType.cast v : Int64).toInt

/-- Whether no entry of `x` is negative, after the conversion to `int64`, stopping at the first
negative one. -/
@[specialize] def binsNonneg [AsType α Int64] (x : NDArray α) : Bool :=
  uall x.shape.size fun i hi =>
    decide (0 ≤ binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi)))

/-- The number of bins of `bincount`: one more than the largest value, at least `minlength`. -/
@[specialize] def binsLength [AsType α Int64] (x : NDArray α) (minlength : Nat) : Nat :=
  Max.max (ufold x.shape.size (fun i hi m =>
    Max.max m ((binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat + 1)) 0)
    minlength

/-- The counts of `bincount` in `len` bins, added in place. -/
@[specialize] def binCountsBuf [AsType α Int64] (x : NDArray α) (len : Nat) : Storage.Buf Nat :=
  ufold x.shape.size (fun i hi acc =>
    Storage.modifyBuf acc
      (binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat (· + 1))
    (Storage.ofFn len fun _ => 0)

/-- The sums of the weights of `bincount` in `len` bins, in the order of `x`, added in place. -/
@[specialize] def binWeightsBuf {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    (x : NDArray α) (w : NDArray β) (hw : w.shape.size = x.shape.size) (len : Nat) :
    Storage.Buf Float :=
  ufold x.shape.size (fun i hi acc =>
    Storage.modifyBuf acc (binInt (Storage.get x.buf i (by rw [x.size_buf]; exact hi))).toNat
      (· + (AsType.cast (Storage.get w.buf i (by rw [w.size_buf, hw]; exact hi)) : Float)))
    (Storage.ofFn len fun _ => 0)

theorem size_ufold_modifyBuf {γ : Type} [Storage γ] (n : Nat) (k : (i : Nat) → i < n → Nat)
    (f : (i : Nat) → i < n → γ → γ) (init : Storage.Buf γ) :
    Storage.size (ufold n (fun i hi acc => Storage.modifyBuf acc (k i hi) (f i hi)) init) =
      Storage.size init := by
  rw [ufold_eq_fold]
  exact Nat.fold_induction _ init (fun _ c => Storage.size c = Storage.size init) rfl
    fun i hi c hc => by simp only [Storage.size_modifyBuf, hc]

theorem size_binCountsBuf [AsType α Int64] (x : NDArray α) (len : Nat) :
    Storage.size (binCountsBuf x len) = len := by
  rw [binCountsBuf, size_ufold_modifyBuf, Storage.size_ofFn]

theorem size_binWeightsBuf {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    (x : NDArray α) (w : NDArray β) (hw : w.shape.size = x.shape.size) (len : Nat) :
    Storage.size (binWeightsBuf x w hw len) = len := by
  rw [binWeightsBuf, size_ufold_modifyBuf, Storage.size_ofFn]

/-- `bincount?`, reading the buffer of `x` in place. -/
@[specialize] def bincountImpl? [AsType α Int64] (x : NDArray α) (minlength : Nat := 0) :
    Option (NDArray Nat) :=
  if x.ndim ≠ 1 then none
  else if binsNonneg x then
    let len := binsLength x minlength
    some ⟨[len], binCountsBuf x len, by rw [size_binCountsBuf]; simp⟩
  else none

/-- `bincountWeights?`, reading the buffers of `x` and `w` in place, and adding the weights in place
in a buffer of `float64`. -/
@[specialize] def bincountWeightsImpl? {β : Type} [Storage β] [AsType α Int64] [AsType β Float]
    (x : NDArray α) (w : NDArray β) (minlength : Nat := 0) : Option (NDArray Float) :=
  if x.ndim ≠ 1 then none
  else if binsNonneg x then
    if hw : w.ndim ≠ 1 ∨ w.shape.size ≠ x.shape.size then none
    else
      let len := binsLength x minlength
      some ⟨[len], binWeightsBuf x w (by lia) len, by rw [size_binWeightsBuf]; simp⟩
  else none

/-- The counts of `histogram` in `n` bins: for each entry `x` of `a`, read as `float64` by `f`, that
lies in `[first, last]`, in order, one more in its bin `histBin`. -/
@[specialize] def histCountsBuf (f : α → Float) (a : NDArray α) (edges : Array Float)
    (first last denom : Float) (n : Nat) : Storage.Buf Nat :=
  ufold a.shape.size (fun i hi acc =>
    let x := f (Storage.get a.buf i (by rw [a.size_buf]; exact hi))
    if first ≤ x && x ≤ last then Storage.modifyBuf acc (histBin edges first denom n x) (· + 1)
    else acc)
    (Storage.ofFn n fun _ => 0)

theorem size_histCountsBuf (f : α → Float) (a : NDArray α) (edges : Array Float)
    (first last denom : Float) (n : Nat) :
    Storage.size (histCountsBuf f a edges first last denom n) = n := by
  rw [histCountsBuf, ufold_eq_fold]
  refine Nat.fold_induction _ _ (fun _ c => Storage.size c = n) (Storage.size_ofFn _ _) ?_
  intro i hi c hc
  dsimp only
  split
  · rw [Storage.size_modifyBuf, hc]
  · exact hc

/-- `histOuterFloat`, testing whether `a` is empty on its shape: `a.toArray` of a `float64` array
copies its entries into an `Array`. -/
def histOuterFloatImpl (a : NDArray Float) (range : Option (Float × Float)) :
    Option (Float × Float × Float) :=
  let fin (f l : Float) : Option (Float × Float × Float) :=
    if !(f.isFinite && l.isFinite) then none
    else if f == l then some (f - 0.5, l + 0.5, (l + 0.5) - (f - 0.5)) else some (f, l, l - f)
  match range with
  | some (f, l) => if f > l then none else fin f l
  | none =>
    if a.shape.size = 0 then some (0, 1, 1)
    else do
      let mn ← a.min? none
      let mx ← a.max? none
      fin (mn.toArray.getD 0 0) (mx.toArray.getD 0 0)

theorem histOuterFloatImpl_eq (a : NDArray Float) (range : Option (Float × Float)) :
    histOuterFloatImpl a range = histOuterFloat a range := by
  unfold histOuterFloatImpl histOuterFloat
  cases range with
  | some r => rfl
  | none => simp only [size_toArray]

/-- `histogram?`, counting the entries in their bins in one pass over the buffer. Inlined, so that
`histCountsBuf` is specialized where it is called: compiled here, without arguments to specialize
on, it read the entries through the instance of `Storage Float`. -/
@[inline] def histogramImpl? (a : NDArray Float) (n : Nat)
    (range : Option (Float × Float) := none) : Option (NDArray Nat × NDArray Float) :=
  if n = 0 then none
  else
    match histOuterFloatImpl a range with
    | none => none
    | some (first, last, denom) =>
      match histEdges first last n with
      | none => none
      | some edges =>
        some (⟨[n], histCountsBuf id a edges first last denom n, by
            rw [size_histCountsBuf]; simp⟩,
          ofArray [edges.size] edges (by simp))

/-- `histogramInt?`, counting the entries in their bins in one pass over the buffer. With a range,
the outer edges do not read the entries. -/
@[specialize] def histogramIntImpl? [AsType α Float] (a : NDArray α) (toInt : α → Int) (n : Nat)
    (range : Option (Float × Float) := none) : Option (NDArray Nat × NDArray Float) :=
  if n = 0 then none
  else
    match histOuterInt (if range.isSome then [] else a.toList.map toInt) range with
    | none => none
    | some (first, last, denom) =>
      match histEdges first last n with
      | none => none
      | some edges =>
        some (⟨[n], histCountsBuf AsType.cast a edges first last denom n, by
            rw [size_histCountsBuf]; simp⟩,
          ofArray [edges.size] edges (by simp))

/-- The sums of the weights of `histogram` in `n` bins for the `len` entries of `a` from position
`start` on: the weight of each entry in `[first, last]`, in order and from `0`, added to its bin. -/
@[inline] def histWeightsBlock (a w : NDArray Float) (hw : w.shape.size = a.shape.size)
    (edges : Array Float) (first last denom : Float) (n start len : Nat)
    (h : start + len ≤ a.shape.size) : Storage.Buf Float :=
  ufold len (fun j hj acc =>
    let x := Storage.get a.buf (start + j) (by rw [a.size_buf]; lia)
    if first ≤ x && x ≤ last then
      Storage.modifyBuf acc (histBin edges first denom n x)
        (· + Storage.get w.buf (start + j) (by rw [w.size_buf, hw]; lia))
    else acc)
    (Storage.ofFn n fun _ => 0)

/-- The entry at position `i` of a buffer of `float64`, `0` past its end. -/
@[inline] def floatGetD (b : Storage.Buf Float) (i : Nat) : Float :=
  if h : i < Storage.size b then Storage.get b i h else 0

/-- The sums of the weights of `histogram` in `n` bins, by blocks of `65536` entries as NumPy: the
sums of each block (`histWeightsBlock`) are added to the sums of the previous blocks. Inlined, as
`histogramWeightedImpl?`: it has no argument to specialize on, and its loops are specialized where
it is inlined. -/
@[inline] def histWeightsBuf (a w : NDArray Float) (hw : w.shape.size = a.shape.size)
    (edges : Array Float) (first last denom : Float) (n : Nat) : Storage.Buf Float :=
  ufold ((a.shape.size + 65535) / 65536) (fun b _ acc =>
    let blk := histWeightsBlock a w hw edges first last denom n (b * 65536)
      (Min.min 65536 (a.shape.size - b * 65536)) (by lia)
    Storage.ofFn n fun i => floatGetD acc i + floatGetD blk i)
    (Storage.ofFn n fun _ => 0)

theorem size_histWeightsBuf (a w : NDArray Float) (hw : w.shape.size = a.shape.size)
    (edges : Array Float) (first last denom : Float) (n : Nat) :
    Storage.size (histWeightsBuf a w hw edges first last denom n) = n := by
  rw [histWeightsBuf, ufold_eq_fold]
  exact Nat.fold_induction _ _ (fun _ c => Storage.size c = n) (Storage.size_ofFn _ _)
    fun _ _ _ _ => Storage.size_ofFn _ _

/-- `histogramWeighted?`, adding the weights in their bins in one pass over the buffers, by blocks
of `65536` entries. Inlined, as `histogramImpl?`. -/
@[inline] def histogramWeightedImpl? (a w : NDArray Float) (n : Nat)
    (range : Option (Float × Float) := none) : Option (NDArray Float × NDArray Float) :=
  if n = 0 then none
  else if hw : w.shape ≠ a.shape then none
  else
    match histOuterFloatImpl a range with
    | none => none
    | some (first, last, denom) =>
      match histEdges first last n with
      | none => none
      | some edges =>
        some (⟨[n], histWeightsBuf a w (by rw [Decidable.not_not.1 hw]) edges first last denom n, by
            rw [size_histWeightsBuf]; simp⟩,
          ofArray [edges.size] edges (by simp))

end NDArray

end Numeric
