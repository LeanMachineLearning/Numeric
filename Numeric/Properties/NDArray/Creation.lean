/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Creation
import all Numeric.NDArray.Creation
public import Numeric.Properties.NDArray.Join
import all Numeric.NDArray.Broadcast

/-!
# Properties of `Numeric.NDArray.Creation`

The theorems about the definitions of `Numeric.NDArray.Creation`: the shapes and the entries of
their results, when they succeed, and their other properties. The specifications are in
`Numeric.NDArray.Creation`, their code in `Numeric.NDArray.Creation.Impl`.

## Main theorems

* `getElem_empty`, `getElem_fullLike`, `getElem_zerosLike`, `getElem_onesLike`.
* `arange?_eq`, `shape_of_arange?_eq_some`, `getElem_of_arange?_eq_some` (and the same for
  `arangeFloat?`): the length `arangeLengthInt?` and the entries `arangeValue`;
  `arangeCeil?_eq_none_iff`, `arangeCeil?_eq_some`, `arangeLengthInt?_eq`: how the length is
  computed.
* `getElem_linspace`: the entries are NumPy's floating-point expressions `linspaceAt`;
  `getElem_linspace_last`: with the endpoint, the last entry is `stop`.
* `getElem_logspace`; `isSome_geomspace?`, `geomspace?_eq`, `getElem_of_geomspace?_eq_some`
  (entries `geomspaceAt`), `getElem_zero_of_geomspace?_eq_some` and
  `getElem_last_of_geomspace?_eq_some` (the endpoints NumPy forces).
* `getElem_getElem_meshgrid`.
* `getElem_tril`, `getElem_triu`, `isSome_tril?`, `getElem_tril?_of_ndim_eq_one`, `tril!_eq`, and
  the same for `triu`.
* `getElem_identity`.
-/

public section

universe u v

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-! ### Arrays of a given shape -/

@[simp] theorem shape_empty [Zero α] (s : Shape) : (empty s : NDArray α).shape = s := by rfl

@[simp] theorem getElem_empty [Zero α] (s : Shape) (j : List Nat)
    (hj : InBounds j (empty s : NDArray α).shape) : (empty s : NDArray α)[j] = 0 :=
  getElem_full s 0 j hj

@[simp] theorem shape_emptyLike [Zero α] (a : NDArray α) : a.emptyLike.shape = a.shape := by rfl

@[simp] theorem getElem_emptyLike [Zero α] (a : NDArray α) (j : List Nat)
    (hj : InBounds j a.emptyLike.shape) : a.emptyLike[j] = 0 :=
  getElem_full a.shape 0 j hj

@[simp] theorem shape_fullLike (a : NDArray α) (x : β) : (a.fullLike x).shape = a.shape := by rfl

@[simp] theorem getElem_fullLike (a : NDArray α) (x : β) (j : List Nat)
    (hj : InBounds j (a.fullLike x).shape) : (a.fullLike x)[j] = x :=
  getElem_full a.shape x j hj

@[simp] theorem shape_zerosLike [Zero α] (a : NDArray α) : a.zerosLike.shape = a.shape := by rfl

@[simp] theorem getElem_zerosLike [Zero α] (a : NDArray α) (j : List Nat)
    (hj : InBounds j a.zerosLike.shape) : a.zerosLike[j] = 0 :=
  getElem_full a.shape 0 j hj

@[simp] theorem shape_onesLike [One α] (a : NDArray α) : a.onesLike.shape = a.shape := by rfl

@[simp] theorem getElem_onesLike [One α] (a : NDArray α) (j : List Nat)
    (hj : InBounds j a.onesLike.shape) : a.onesLike[j] = 1 :=
  getElem_full a.shape 1 j hj

/-! ### `arange` -/

section Arange

variable {γ : Type} [Storage γ] [Add γ] [Sub γ] [Mul γ]

@[simp] theorem shape_arangeFill (idx : Nat → γ) (n : Nat) (x0 x1 : γ) :
    (arangeFill idx n x0 x1).shape = [n] := by rfl

/-- The entry `i` of `arangeFill idx n x0 x1` is `x0`, `x1`, or `x0 + idx i * (x1 - x0)` for
`i ≥ 2`. -/
@[simp] theorem getElem_arangeFill (idx : Nat → γ) (n : Nat) (x0 x1 : γ) (j : List Nat)
    (hj : InBounds j (arangeFill idx n x0 x1).shape) :
    (arangeFill idx n x0 x1)[j] = arangeValue idx x0 x1 (j.headD 0) := by
  simp only [arangeFill, getElem_ofFn]

variable [CastTarget γ]

/-- `arange?` computes its length with `arangeLengthInt?`, and its entries with `arangeFill` from
`start` and `start + step` converted to `γ`. -/
theorem arange?_eq (start stop step : Int) :
    (arange? start stop step : Option (NDArray γ)) =
      (arangeLengthInt? start stop step).map fun n =>
        arangeFill castIdx n (CastTarget.ofInt64 (Int64.ofInt start))
          (CastTarget.ofInt64 (Int64.ofInt (start + step))) := by
  rfl

theorem isSome_arange? (start stop step : Int) :
    (arange? start stop step : Option (NDArray γ)).isSome ↔
      (arangeLengthInt? start stop step).isSome := by
  rw [arange?_eq, Option.isSome_map]

theorem arange!_eq {start stop step : Int} {n : Nat} (h : arangeLengthInt? start stop step = some n) :
    (arange! start stop step : NDArray γ) =
      arangeFill castIdx n (CastTarget.ofInt64 (Int64.ofInt start))
        (CastTarget.ofInt64 (Int64.ofInt (start + step))) := by
  simp only [arange!, arange?, h, Option.map_some, getOrPanic]

/-- `arangeFloat?` computes its length with `arangeLengthFloat?`, and its entries with `arangeFill`
from `start` and `start + step` converted to `γ`. -/
theorem arangeFloat?_eq (start stop step : Float) :
    (arangeFloat? start stop step : Option (NDArray γ)) =
      (arangeLengthFloat? start stop step).map fun n =>
        arangeFill castIdx n (CastTarget.ofFloat start) (CastTarget.ofFloat (start + step)) := by
  rfl

theorem isSome_arangeFloat? (start stop step : Float) :
    (arangeFloat? start stop step : Option (NDArray γ)).isSome ↔
      (arangeLengthFloat? start stop step).isSome := by
  rw [arangeFloat?_eq, Option.isSome_map]

theorem arangeFloat!_eq {start stop step : Float} {n : Nat}
    (h : arangeLengthFloat? start stop step = some n) :
    (arangeFloat! start stop step : NDArray γ) =
      arangeFill castIdx n (CastTarget.ofFloat start) (CastTarget.ofFloat (start + step)) := by
  simp only [arangeFloat!, arangeFloat?, h, Option.map_some, getOrPanic]

/-- `arange` fails exactly for a zero step, an argument out of the range of `int64`, or a length
beyond `2 ^ 63`. -/
theorem arangeLengthInt?_eq_none_of_step_eq_zero (start stop : Int) :
    arangeLengthInt? start stop 0 = none := by
  simp [arangeLengthInt?]

theorem arangeLengthFloat?_eq_none_of_step_eq_zero (start stop step : Float) (h : step == 0) :
    arangeLengthFloat? start stop step = none := by
  simp [arangeLengthFloat?, h]

/-- The shape of a successful `arange?`: one axis, of the length `arangeLengthInt?`. -/
theorem shape_of_arange?_eq_some {start stop step : Int} {a : NDArray γ}
    (h : arange? start stop step = some a) : a.shape = [(arangeLengthInt? start stop step).getD 0] := by
  rw [arange?_eq] at h
  cases hn : arangeLengthInt? start stop step with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn, Option.map_some, Option.some.injEq] at h
    rw [← h]; rfl

/-- The entry `i` of a successful `arange?`: `start`, `start + step`, then
`start + i * ((start + step) - start)`, computed in `γ` (`arangeValue`). -/
theorem getElem_of_arange?_eq_some {start stop step : Int} {a : NDArray γ}
    (h : arange? start stop step = some a) (j : List Nat) (hj : InBounds j a.shape) :
    a[j] = arangeValue castIdx (CastTarget.ofInt64 (Int64.ofInt start))
      (CastTarget.ofInt64 (Int64.ofInt (start + step))) (j.headD 0) := by
  rw [arange?_eq] at h
  cases hn : arangeLengthInt? start stop step with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn, Option.map_some, Option.some.injEq] at h
    subst h
    rw [getElem_arangeFill]

/-- The shape of a successful `arangeFloat?`: one axis, of the length `arangeLengthFloat?`. -/
theorem shape_of_arangeFloat?_eq_some {start stop step : Float} {a : NDArray γ}
    (h : arangeFloat? start stop step = some a) :
    a.shape = [(arangeLengthFloat? start stop step).getD 0] := by
  rw [arangeFloat?_eq] at h
  cases hn : arangeLengthFloat? start stop step with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn, Option.map_some, Option.some.injEq] at h
    rw [← h]; rfl

/-- The entry `i` of a successful `arangeFloat?`: `start`, `start + step`, then
`start + i * ((start + step) - start)`, computed in `γ` (`arangeValue`). -/
theorem getElem_of_arangeFloat?_eq_some {start stop step : Float} {a : NDArray γ}
    (h : arangeFloat? start stop step = some a) (j : List Nat) (hj : InBounds j a.shape) :
    a[j] = arangeValue castIdx (CastTarget.ofFloat start) (CastTarget.ofFloat (start + step))
      (j.headD 0) := by
  rw [arangeFloat?_eq] at h
  cases hn : arangeLengthFloat? start stop step with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn, Option.map_some, Option.some.injEq] at h
    subst h
    rw [getElem_arangeFill]

/-- `arangeCeil? v` fails exactly when `ceil v` is NaN or beyond `±2 ^ 63`. -/
theorem arangeCeil?_eq_none_iff (v : Float) :
    arangeCeil? v = none ↔ v.ceil.isNaN = true ∨ v.ceil < -twoPow63 ∨ twoPow63 < v.ceil := by
  unfold arangeCeil?
  dsimp only
  by_cases h1 : v.ceil.isNaN = true
  · simp [h1]
  · by_cases h2 : v.ceil < -twoPow63 ∨ twoPow63 < v.ceil
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, or_true]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, false_or]
      split <;> simp

/-- Where it succeeds, `arangeCeil? v` is `0` when `ceil v ≤ 0` or `ceil v = 2 ^ 63`, and `ceil v`
converted to an integer otherwise. -/
theorem arangeCeil?_eq_some {v : Float} (h : arangeCeil? v ≠ none) :
    arangeCeil? v = some (if v.ceil ≤ 0 ∨ (v.ceil == twoPow63) = true then 0 else v.ceil.toUInt64.toNat) := by
  unfold arangeCeil? at h ⊢
  dsimp only at h ⊢
  by_cases h1 : v.ceil.isNaN = true
  · simp [h1] at h
  · by_cases h2 : v.ceil < -twoPow63 ∨ twoPow63 < v.ceil
    · simp [h1, h2] at h
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl

/-- The length that `arangeCeil?` gives is below `2 ^ 64`. -/
theorem lt_of_arangeCeil?_eq_some {v : Float} {n : Nat} (h : arangeCeil? v = some n) : n < 2 ^ 64 := by
  rw [arangeCeil?_eq_some (by rw [h]; simp), Option.some.injEq] at h
  subst h
  split
  · exact Nat.two_pow_pos 64
  · exact UInt64.toNat_lt _

/-- `arange` with an integer `stop = start` and a valid step is empty. -/
theorem arangeLengthInt?_self {start step : Int} (hs : step ≠ 0) (h1 : InInt64Range start)
    (h2 : InInt64Range step) : arangeLengthInt? start start step = some 0 := by
  simp [arangeLengthInt?, hs, h1, h2]

/-- For integer arguments in the range of `int64`, a nonzero step and `stop ≠ start`, the length of
`arange` is `arangeCeil?` of Python's true division `(stop - start) / step`. -/
theorem arangeLengthInt?_eq {start stop step : Int} (hs : step ≠ 0) (h1 : InInt64Range start)
    (h2 : InInt64Range stop) (h3 : InInt64Range step) (hne : stop ≠ start) :
    arangeLengthInt? start stop step = arangeCeil? (intDivFloat (stop - start) step) := by
  simp [arangeLengthInt?, hs, h1, h2, h3, hne]

/-- `arangeLengthInt?` fails for an argument outside the range of `int64`. -/
theorem arangeLengthInt?_eq_none_of_not_inRange {start stop step : Int}
    (h : ¬ (InInt64Range start ∧ InInt64Range stop ∧ InInt64Range step)) :
    arangeLengthInt? start stop step = none := by
  simp only [arangeLengthInt?, h, not_false_eq_true, or_true, ↓reduceIte]

end Arange

/-! ### `linspace` -/

section Linspace

variable {γ : Type} [Storage γ] [CastTarget γ] [Add γ] [Sub γ] [Mul γ] [Div γ] [BEq γ] [Zero γ]

@[simp] theorem shape_linspace (start stop : γ) (num : Nat) (endpoint : Bool) :
    (linspace start stop num endpoint).shape = [num] := by
  rfl

/-- The entry `i` of `linspace start stop num endpoint` is NumPy's, `linspaceAt`. -/
@[simp] theorem getElem_linspace (start stop : γ) (num : Nat) (endpoint : Bool) (j : List Nat)
    (hj : InBounds j (linspace start stop num endpoint).shape) :
    (linspace start stop num endpoint)[j] = linspaceAt start stop num endpoint (j.headD 0) := by
  simp only [linspace, getElem_ofFn]

/-- With the endpoint and at least two entries, the last entry of `linspace` is `stop` exactly, as
NumPy forces it. -/
theorem getElem_linspace_last (start stop : γ) {num : Nat} (hn : 1 < num) :
    (linspace start stop num true)[[num - 1]]'(by rw [shape_linspace]; exact ⟨by lia, trivial⟩) =
      stop := by
  rw [getElem_linspace]
  simp [linspaceAt, hn, show num - 1 + 1 = num by lia]

end Linspace

/-! ### `meshgrid` -/

@[simp] theorem shape_spreadAlong (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) : (spreadAlong x t ax hax hN).shape = t := by
  rfl

/-- The entry of `spreadAlong x t ax` at `j` is the entry of `x` at the row-major position
`j[ax]`. -/
theorem getElem_spreadAlong (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) (j : List Nat) (hj : InBounds j (spreadAlong x t ax hax hN).shape) :
    (spreadAlong x t ax hax hN)[j] =
      x.toArray[j[ax]'(spreadAlong_lt hax (by simpa using hj))]'(spreadAlong_entry_lt hax hN
        (by simpa using hj)) := by
  simp only [spreadAlong, getElem_ofFn]

@[simp] theorem length_meshgrid (xs : List (NDArray α)) (ix : MeshIndexing) :
    (meshgrid xs ix).length = xs.length := by
  simp [meshgrid]

/-- The arrays of `meshgrid` all have the shape `meshShape ix`, of the numbers of entries of the
inputs. -/
@[simp] theorem shape_getElem_meshgrid (xs : List (NDArray α)) (ix : MeshIndexing) (k : Nat)
    (hk : k < (meshgrid xs ix).length) :
    ((meshgrid xs ix)[k]).shape = meshShape ix (xs.map (·.shape.size)) := by
  simp [meshgrid]

theorem meshgrid_axis_lt {xs : List (NDArray α)} {ix : MeshIndexing} {k : Nat}
    (hk : k < (meshgrid xs ix).length) {j : List Nat} (hj : InBounds j ((meshgrid xs ix)[k]).shape) :
    meshAxis ix xs.length k < j.length := by
  rw [hj.length_eq, shape_getElem_meshgrid]
  have := meshAxis_lt (ix := ix) (ns := xs.map (·.shape.size)) (k := k) (by simpa using hk)
  simpa using this

theorem meshgrid_entry_lt {xs : List (NDArray α)} {ix : MeshIndexing} {k : Nat}
    (hk : k < (meshgrid xs ix).length) {j : List Nat} (hj : InBounds j ((meshgrid xs ix)[k]).shape) :
    j[meshAxis ix xs.length k]'(meshgrid_axis_lt hk hj) < (xs[k]'(by simpa using hk)).toArray.size := by
  have hk' : k < xs.length := by simpa using hk
  have hj' : InBounds j (meshShape ix (xs.map (·.shape.size))) := by
    rw [← shape_getElem_meshgrid xs ix k hk]; exact hj
  have := hj'.getElem_lt _ (meshgrid_axis_lt hk hj)
  have hN := getElem_meshShape_meshAxis (ix := ix) (ns := xs.map (·.shape.size)) (k := k)
    (by simpa using hk)
  simp only [List.length_map, List.getElem_map] at hN
  simp only [hN] at this
  simpa using this

/-- The array `k` of `meshgrid xs ix` has at `j` the entry of the input `k` at the row-major
position `j[meshAxis ix xs.length k]`. -/
theorem getElem_getElem_meshgrid (xs : List (NDArray α)) (ix : MeshIndexing) (k : Nat)
    (hk : k < (meshgrid xs ix).length) (j : List Nat) (hj : InBounds j ((meshgrid xs ix)[k]).shape) :
    (meshgrid xs ix)[k][j] = (xs[k]'(by simpa using hk)).toArray[j[meshAxis ix xs.length k]'(
      meshgrid_axis_lt hk hj)]'(meshgrid_entry_lt hk hj) := by
  simp only [meshgrid, List.getElem_ofFn]
  rw [getElem_spreadAlong]
  rfl

/-- The entry at position `p` of a 1-dimensional array. -/
theorem getElem_toArray_of_shape_eq {a : NDArray α} {n : Nat} (hs : a.shape = [n]) (p : Nat)
    (hp : p < a.toArray.size) : a.toArray[p] = a[[p]]'(by
      rw [hs]; exact ⟨by simpa [hs] using hp, trivial⟩) := by
  rw [getElem_toArray]
  apply getElem_congr_idx
  simp [hs]

/-- For 1-dimensional inputs, as in the array API, the array `k` of `meshgrid xs ix` has at `j` the
entry of the input `k` at `j[meshAxis ix xs.length k]`. -/
theorem getElem_getElem_meshgrid_of_shape_eq (xs : List (NDArray α)) (ix : MeshIndexing) (k : Nat)
    (hk : k < (meshgrid xs ix).length) {n : Nat} (hs : (xs[k]'(by simpa using hk)).shape = [n])
    (j : List Nat) (hj : InBounds j ((meshgrid xs ix)[k]).shape) :
    (meshgrid xs ix)[k][j] = (xs[k]'(by simpa using hk))[[j[meshAxis ix xs.length k]'(
      meshgrid_axis_lt hk hj)]]'(by
        have := meshgrid_entry_lt hk hj
        rw [size_toArray, hs] at this
        rw [hs]; exact ⟨by simpa using this, trivial⟩) := by
  rw [getElem_getElem_meshgrid, getElem_toArray_of_shape_eq hs]

/-! ### `tril` and `triu` -/

@[simp] theorem shape_tril [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) :
    (a.tril k h).shape = a.shape := by rfl

@[simp] theorem shape_triu [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) :
    (a.triu k h).shape = a.shape := by rfl

/-- `tril` keeps the entry at `[..., i, l]` when `l ≤ i + k`, and replaces it by `0` otherwise. -/
theorem getElem_tril [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.tril k h).shape) :
    (a.tril k h)[j] =
      if ((j.getD (a.ndim - 1) 0 : Nat) : Int) ≤ (j.getD (a.ndim - 2) 0 : Nat) + k then
        a[j]'(by simpa using hj)
      else 0 := by
  exact getElem_ofFn ..

/-- `triu` keeps the entry at `[..., i, l]` when `i + k ≤ l`, and replaces it by `0` otherwise. -/
theorem getElem_triu [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.triu k h).shape) :
    (a.triu k h)[j] =
      if ((j.getD (a.ndim - 2) 0 : Nat) : Int) + k ≤ (j.getD (a.ndim - 1) 0 : Nat) then
        a[j]'(by simpa using hj)
      else 0 := by
  exact getElem_ofFn ..

/-! ### `tril?` and `triu?` -/

theorem tril?_of_two_le [Zero α] {a : NDArray α} (k : Int) (h : 2 ≤ a.ndim) :
    a.tril? k = some (a.tril k h) := by
  simp only [tril?, h, ↓reduceDIte]

theorem triu?_of_two_le [Zero α] {a : NDArray α} (k : Int) (h : 2 ≤ a.ndim) :
    a.triu? k = some (a.triu k h) := by
  simp only [triu?, h, ↓reduceDIte]

/-- `tril?` and `triu?` fail exactly on 0-dimensional arrays. -/
theorem isSome_tril? [Zero α] (a : NDArray α) (k : Int) : (a.tril? k).isSome ↔ a.ndim ≠ 0 := by
  unfold tril?
  split
  · simp only [Option.isSome_some, true_iff]; lia
  · split
    · simp only [Option.isSome_some, true_iff]; lia
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Classical.not_not]; lia

theorem isSome_triu? [Zero α] (a : NDArray α) (k : Int) : (a.triu? k).isSome ↔ a.ndim ≠ 0 := by
  unfold triu?
  split
  · simp only [Option.isSome_some, true_iff]; lia
  · split
    · simp only [Option.isSome_some, true_iff]; lia
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Classical.not_not]; lia

theorem tril?_of_ndim_eq_one [Zero α] {a : NDArray α} (k : Int) (h1 : a.ndim = 1) :
    a.tril? k = some ((a.broadcastTo [a.shape.getD 0 0, a.shape.getD 0 0]
      (broadcastsTo_square h1)).tril k (by simp [ndim])) := by
  have h : ¬ 2 ≤ a.ndim := by lia
  simp only [tril?, h, ↓reduceDIte]
  simp only [h1, ↓reduceDIte]

theorem triu?_of_ndim_eq_one [Zero α] {a : NDArray α} (k : Int) (h1 : a.ndim = 1) :
    a.triu? k = some ((a.broadcastTo [a.shape.getD 0 0, a.shape.getD 0 0]
      (broadcastsTo_square h1)).triu k (by simp [ndim])) := by
  have h : ¬ 2 ≤ a.ndim := by lia
  simp only [triu?, h, ↓reduceDIte]
  simp only [h1, ↓reduceDIte]

theorem shape_eq_singleton_of_ndim_eq_one {a : NDArray α} (h1 : a.ndim = 1) :
    a.shape = [a.shape.getD 0 0] := by
  have : a.shape.length = 1 := h1
  match a.shape, this with
  | [n], _ => rfl

/-- The entry of a 1-dimensional array broadcast to a square matrix. -/
theorem broadcastIndex_square {n : Nat} {j : List Nat} (hj : InBounds j [n, n]) :
    broadcastIndex [n] j = [j.getD 1 0] := by
  match j, hj with
  | [i, l], hj =>
    simp only [broadcastIndex, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_one_sub_one,
      List.drop_succ_cons, List.drop_zero, broadcastIndexAux, List.getD_cons_succ,
      List.getD_cons_zero, List.cons.injEq, and_true]
    split
    · have := hj.2.1; lia
    · rfl

theorem shape_tril?_of_ndim_eq_one [Zero α] {a b : NDArray α} {k : Int} (h1 : a.ndim = 1)
    (hb : a.tril? k = some b) : b.shape = [a.shape.getD 0 0, a.shape.getD 0 0] := by
  rw [tril?_of_ndim_eq_one k h1, Option.some.injEq] at hb
  rw [← hb, shape_tril, shape_broadcastTo]

theorem shape_triu?_of_ndim_eq_one [Zero α] {a b : NDArray α} {k : Int} (h1 : a.ndim = 1)
    (hb : a.triu? k = some b) : b.shape = [a.shape.getD 0 0, a.shape.getD 0 0] := by
  rw [triu?_of_ndim_eq_one k h1, Option.some.injEq] at hb
  rw [← hb, shape_triu, shape_broadcastTo]

theorem tril?_entry_lt {a : NDArray α} (h1 : a.ndim = 1) {j : List Nat}
    (hj : InBounds j [a.shape.getD 0 0, a.shape.getD 0 0]) : InBounds [j.getD 1 0] a.shape := by
  have hs := shape_eq_singleton_of_ndim_eq_one h1
  rw [← broadcastIndex_square hj, hs]
  exact inBounds_broadcastIndex (hs ▸ broadcastsTo_square h1) hj

/-- For a 1-dimensional array `a`, `tril? a k` is the matrix whose entry at `[i, l]` is `a[l]` when
`l ≤ i + k`, and `0` otherwise. -/
theorem getElem_tril?_of_ndim_eq_one [Zero α] {a b : NDArray α} {k : Int} (h1 : a.ndim = 1)
    (hb : a.tril? k = some b) (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = if ((j.getD 1 0 : Nat) : Int) ≤ (j.getD 0 0 : Nat) + k then
      a[[j.getD 1 0]]'(tril?_entry_lt h1 (shape_tril?_of_ndim_eq_one h1 hb ▸ hj)) else 0 := by
  have hj' : InBounds j [a.shape.getD 0 0, a.shape.getD 0 0] := shape_tril?_of_ndim_eq_one h1 hb ▸ hj
  rw [tril?_of_ndim_eq_one k h1, Option.some.injEq] at hb
  subst hb
  rw [getElem_tril]
  simp only [ndim, shape_broadcastTo, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.add_one_sub_one, Nat.sub_self]
  split
  · rw [getElem_broadcastTo]
    apply getElem_congr_idx
    have hs := shape_eq_singleton_of_ndim_eq_one h1
    rw [hs]
    exact broadcastIndex_square hj'
  · rfl

/-- For a 1-dimensional array `a`, `triu? a k` is the matrix whose entry at `[i, l]` is `a[l]` when
`i + k ≤ l`, and `0` otherwise. -/
theorem getElem_triu?_of_ndim_eq_one [Zero α] {a b : NDArray α} {k : Int} (h1 : a.ndim = 1)
    (hb : a.triu? k = some b) (j : List Nat) (hj : InBounds j b.shape) :
    b[j] = if ((j.getD 0 0 : Nat) : Int) + k ≤ (j.getD 1 0 : Nat) then
      a[[j.getD 1 0]]'(tril?_entry_lt h1 (shape_triu?_of_ndim_eq_one h1 hb ▸ hj)) else 0 := by
  have hj' : InBounds j [a.shape.getD 0 0, a.shape.getD 0 0] := shape_triu?_of_ndim_eq_one h1 hb ▸ hj
  rw [triu?_of_ndim_eq_one k h1, Option.some.injEq] at hb
  subst hb
  rw [getElem_triu]
  simp only [ndim, shape_broadcastTo, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.add_one_sub_one, Nat.sub_self]
  split
  · rw [getElem_broadcastTo]
    apply getElem_congr_idx
    have hs := shape_eq_singleton_of_ndim_eq_one h1
    rw [hs]
    exact broadcastIndex_square hj'
  · rfl

/-! ### `tril!` and `triu!` -/

/-- `tril!` is `tril?` where it succeeds. -/
theorem tril!_eq [Zero α] {a b : NDArray α} {k : Int} (h : a.tril? k = some b) : a.tril! k = b := by
  simp [tril!, h]

/-- `triu!` is `triu?` where it succeeds. -/
theorem triu!_eq [Zero α] {a b : NDArray α} {k : Int} (h : a.triu? k = some b) : a.triu! k = b := by
  simp [triu!, h]

/-- On an array with at least two axes, `tril!` is `tril`. -/
theorem tril!_of_two_le [Zero α] {a : NDArray α} (k : Int) (h : 2 ≤ a.ndim) :
    a.tril! k = a.tril k h :=
  tril!_eq (tril?_of_two_le k h)

/-- On an array with at least two axes, `triu!` is `triu`. -/
theorem triu!_of_two_le [Zero α] {a : NDArray α} (k : Int) (h : 2 ≤ a.ndim) :
    a.triu! k = a.triu k h :=
  triu!_eq (triu?_of_two_le k h)

/-! ### `logspace`, `geomspace` and `identity` -/

/-- With the endpoint and at least two entries, the last entry of `logspace` is `base` to the power
`stop`. -/
theorem getElem_logspace_last (start stop base : Float) {num : Nat} (hn : 1 < num) :
    (logspace start stop num true base)[[num - 1]]'(by
      rw [shape_logspace]; exact ⟨by lia, trivial⟩) = Float.pow base stop := by
  rw [getElem_logspace]
  simp [linspaceAt, hn, show num - 1 + 1 = num by lia]

/-- `geomspace?` fails when `start` or `stop` is zero, as NumPy raises. -/
theorem geomspace?_eq_none (start stop : Float) (num : Nat) (endpoint : Bool)
    (h : (start == 0 || stop == 0) = true) : geomspace? start stop num endpoint = none := by
  simp [geomspace?, h]

/-- `geomspace?` succeeds exactly when neither `start` nor `stop` is zero, as NumPy checks it with
`==` (so `-0.0` counts as zero, and NaN does not). -/
theorem isSome_geomspace? (start stop : Float) (num : Nat) (endpoint : Bool) :
    (geomspace? start stop num endpoint).isSome ↔ (start == 0 || stop == 0) = false := by
  unfold geomspace?
  split
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rw [h]
    simp
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    simpa using h

/-- The result of `geomspace?`: the 1-dimensional array of length `num` with entries
`geomspaceAt`. -/
theorem geomspace?_eq {start stop : Float} {num : Nat} {endpoint : Bool}
    (h : (start == 0 || stop == 0) = false) :
    geomspace? start stop num endpoint =
      some (ofFn [num] fun j _ => geomspaceAt start stop num endpoint (j.headD 0)) := by
  simp only [geomspace?, h, Bool.false_eq_true, ↓reduceIte]

/-- The shape of a successful `geomspace?`: one axis of length `num`. -/
theorem shape_of_geomspace?_eq_some {start stop : Float} {num : Nat} {endpoint : Bool}
    {g : NDArray Float} (h : geomspace? start stop num endpoint = some g) : g.shape = [num] := by
  have hs := (isSome_geomspace? start stop num endpoint).1 (by rw [h]; rfl)
  rw [geomspace?_eq hs, Option.some.injEq] at h
  rw [← h, shape_ofFn]

/-- The entry `i` of a successful `geomspace?` is `geomspaceAt start stop num endpoint i`. -/
theorem getElem_of_geomspace?_eq_some {start stop : Float} {num : Nat} {endpoint : Bool}
    {g : NDArray Float} (h : geomspace? start stop num endpoint = some g) (j : List Nat)
    (hj : InBounds j g.shape) : g[j] = geomspaceAt start stop num endpoint (j.headD 0) := by
  have hs := (isSome_geomspace? start stop num endpoint).1 (by rw [h]; rfl)
  rw [geomspace?_eq hs, Option.some.injEq] at h
  subst h
  rw [getElem_ofFn]

/-- The first entry of a successful `geomspace?` is `start / s * s`, for `s` the sign of `start`,
computed in floating point. For a nonzero `start` that is not NaN, `s` is `±1` and IEEE arithmetic
makes this `start` exactly, as NumPy guarantees; the theorem assumes nothing about `Float`
arithmetic. -/
theorem getElem_zero_of_geomspace?_eq_some {start stop : Float} {num : Nat} {endpoint : Bool}
    {g : NDArray Float} (h : geomspace? start stop num endpoint = some g) (hn : 0 < num) :
    g[[0]]'(by rw [shape_of_geomspace?_eq_some h]; exact ⟨hn, trivial⟩) =
      start / Scalar.sign start * Scalar.sign start := by
  rw [getElem_of_geomspace?_eq_some h]
  simp only [geomspaceAt, List.headD_cons]
  by_cases h1 : 1 < num
  · simp [show (0 : Nat) ≠ num - 1 by lia]
  · simp [h1]

/-- With `endpoint` and `num > 1`, the last entry of a successful `geomspace?` is `stop / s * s`,
for `s` the sign of `start`, computed in floating point: `stop` exactly in IEEE arithmetic for a
nonzero `start` that is not NaN, as NumPy guarantees. -/
theorem getElem_last_of_geomspace?_eq_some {start stop : Float} {num : Nat}
    {g : NDArray Float} (h : geomspace? start stop num true = some g) (hn : 1 < num) :
    g[[num - 1]]'(by rw [shape_of_geomspace?_eq_some h]; exact ⟨by lia, trivial⟩) =
      stop / Scalar.sign start * Scalar.sign start := by
  rw [getElem_of_geomspace?_eq_some h]
  simp [geomspaceAt, hn]

/-- `identity n` is `eye n n 0`. -/
theorem identity_eq {α : Type u} [Storage α] [Zero α] [One α] (n : Nat) :
    (identity n : NDArray α) = eye n n 0 := by
  rfl

/-- `identity n` is an `n × n` matrix. -/
@[simp] theorem shape_identity [Zero α] [One α] (n : Nat) : (identity n : NDArray α).shape = [n, n] := by
  rfl

/-- The entry of `identity n` at `[i, l]` is `1` if `i = l`, and `0` otherwise. -/
@[simp] theorem getElem_identity [Zero α] [One α] (n : Nat) (j : List Nat)
    (hj : InBounds j (identity n : NDArray α).shape) :
    (identity n : NDArray α)[j] = if j.getD 1 0 = j.getD 0 0 then 1 else 0 := by
  simp only [identity, eye, getElem_ofFn, List.getD_eq_getElem?_getD, Int.add_zero]
  simp only [Int.ofNat_inj]

end NDArray

end Numeric
