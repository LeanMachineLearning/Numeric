/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.ForLean.List
public import Numeric.NDArray.Creation.Impl
import all Numeric.NDArray.Creation.Impl

/-!
# Properties of `Numeric.NDArray.Creation.Impl`

The entries of the code of the creation functions, those of their specifications in
`Numeric.NDArray.Creation`, whose `@[csimp]` theorems follow from them: `getElem_arangeFillImpl`
(`arangeValue`), `getElem_linspaceImpl` (`linspaceAt`), `getElem_spreadAlongImpl`,
`getElem_trilImpl` and `getElem_triuImpl`, and `ofArray_geomspace` for `geomspaceImpl?`.
-/

public section

universe u

namespace Numeric

open Shape

theorem getLast_dropLast_eq_getD {s : Shape} (hs : 2 ≤ s.length) (h : s.dropLast ≠ []) :
    s.dropLast.getLast h = s.getD (s.length - 2) 0 := by
  have := List.getD_getLast?_dropLast hs
  rwa [List.getLast?_eq_some_getLast h, Option.getD_some] at this

/-- A valid multi-index of a 1-dimensional shape is a single position. -/
theorem InBounds.eq_singleton {j : List Nat} {n : Nat} (h : InBounds j [n]) :
    j = [j.headD 0] ∧ j.headD 0 < n := by
  match j, h with
  | [i], h => exact ⟨rfl, h.1⟩

namespace NDArray

variable {α : Type u} [Storage α]

/-! ### `arange` -/

/-- The entries of `arangeFillImpl`: those of the specification `arangeFill`. -/
theorem getElem_arangeFillImpl {γ : Type u} [Storage γ] [Add γ] [Sub γ] [Mul γ] (idx : Nat → γ)
    (n : Nat) (x0 x1 : γ) (j : List Nat) (hj : InBounds j (arangeFillImpl idx n x0 x1).shape) :
    (arangeFillImpl idx n x0 x1)[j] = arangeValue idx x0 x1 (j.headD 0) := by
  obtain ⟨hj1, hlt⟩ := InBounds.eq_singleton (n := n) hj
  rw [getElem_eq_toArray]
  simp only [toArray, arangeFillImpl, Storage.toArray_ofFn, Array.getElem_ofFn]
  have hf : flatIndex [n] j = j.headD 0 := by
    rw [hj1]; simp
  simp only [hf, arangeValue]

/-! ### `linspace` -/

@[simp] theorem shape_linspaceBuild {γ : Type} [Storage γ] [Add γ] (start stop : γ)
    (num last : Nat) (f : Nat → γ) : (linspaceBuild start stop num last f).shape = [num] := by rfl

theorem getElem_linspaceBuild {γ : Type} [Storage γ] [Add γ] (start stop : γ) (num last : Nat)
    (f : Nat → γ) (j : List Nat) (hj : InBounds j (linspaceBuild start stop num last f).shape) :
    (linspaceBuild start stop num last f)[j] =
      if j.headD 0 = last then stop else f (j.headD 0) + start := by
  obtain ⟨hj1, hlt⟩ := InBounds.eq_singleton (n := num) hj
  rw [getElem_eq_toArray]
  simp only [toArray, linspaceBuild, Storage.toArray_ofFn, Array.getElem_ofFn]
  have hf : flatIndex [num] j = j.headD 0 := by
    rw [hj1]; simp
  simp only [hf]

@[simp] theorem shape_linspaceImpl {γ : Type} [Storage γ] [CastTarget γ] [Add γ] [Sub γ] [Mul γ]
    [Div γ] [BEq γ] [Zero γ] (start stop : γ) (num : Nat) (endpoint : Bool) :
    (linspaceImpl start stop num endpoint).shape = [num] := by
  unfold linspaceImpl
  dsimp only
  repeat' split
  all_goals rfl

/-- The entries of `linspaceImpl`: those of the specification `linspace`. -/
theorem getElem_linspaceImpl {γ : Type} [Storage γ] [CastTarget γ] [Add γ] [Sub γ] [Mul γ]
    [Div γ] [BEq γ] [Zero γ] (start stop : γ) (num : Nat) (endpoint : Bool) (j : List Nat)
    (hj : InBounds j (linspaceImpl start stop num endpoint).shape) :
    (linspaceImpl start stop num endpoint)[j] =
      linspaceAt start stop num endpoint (j.headD 0) := by
  have hj' : InBounds j [num] := by simpa using hj
  obtain ⟨-, hlt⟩ := InBounds.eq_singleton hj'
  have hlast : ∀ i, i < num → ((i = if (endpoint && decide (1 < num)) = true then num - 1 else num) ↔
      (endpoint = true ∧ 1 < num ∧ i + 1 = num)) := by
    intro i hi
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      constructor
      · intro hi; exact ⟨h.1, h.2, by lia⟩
      · intro hi; lia
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h
      constructor
      · intro hi; lia
      · intro hi; exact absurd hi.2.1 (h hi.1)
  have key : ∀ f : Nat → γ, linspaceImpl start stop num endpoint = linspaceBuild start stop num
      (if (endpoint && decide (1 < num)) = true then num - 1 else num) f →
      (∀ i, i < num → ¬ (endpoint = true ∧ 1 < num ∧ i + 1 = num) →
        f i + start = linspaceAt start stop num endpoint i) →
      (linspaceImpl start stop num endpoint)[j] =
        linspaceAt start stop num endpoint (j.headD 0) := by
    intro f e hf
    rw [getElem_of_eq e, getElem_linspaceBuild]
    by_cases hc : j.headD 0 = if (endpoint && decide (1 < num)) = true then num - 1 else num
    · rw [ite_eq_left hc]
      have hl := (hlast _ hlt).1 hc
      simp only [linspaceAt, hl, and_self, ↓reduceIte]
    · rw [ite_eq_right hc]
      exact hf _ hlt (fun hl => hc ((hlast _ hlt).2 hl))
  by_cases hdiv : 0 < (if endpoint = true then num - 1 else num)
  · by_cases hstep : ((stop - start) / castIdx (if endpoint = true then num - 1 else num) == 0) = true
    · refine key (fun i => castIdx i / castIdx (if endpoint = true then num - 1 else num) *
        (stop - start)) (by simp only [linspaceImpl, hdiv, hstep, ↓reduceIte]) ?_
      intro i _ hl
      simp only [linspaceAt, hl, hdiv, hstep, ↓reduceIte]
    · refine key (fun i => castIdx i * ((stop - start) /
        castIdx (if endpoint = true then num - 1 else num))) (by
          simp only [linspaceImpl, hdiv, hstep, ↓reduceIte, Bool.false_eq_true]) ?_
      intro i _ hl
      simp only [linspaceAt, hl, hdiv, hstep, ↓reduceIte, Bool.false_eq_true]
  · refine key (fun i => castIdx i * (stop - start)) (by simp only [linspaceImpl, hdiv, ↓reduceIte]) ?_
    intro i _ hl
    simp only [linspaceAt, hl, hdiv, ↓reduceIte]

/-! ### `geomspace` -/

/-- The array that `geomspace?` builds from the entries `L` of `logspace`, with its first entry set
to `a` and, with `endpoint`, its last entry set to `b`, all multiplied by `sg`. -/
theorem ofArray_geomspace (L : Array Float) {n : Nat} (hn : L.size = n) (endpoint : Bool)
    (a b sg : Float) (P : Nat → Float) (hL : ∀ i (hi : i < L.size), L[i] = P i)
    (hr : (Array.map (fun x => x * sg) (if (decide (1 < n) && endpoint) = true then
      (if 0 < n then L.set! 0 a else L).set! (n - 1) b
      else if 0 < n then L.set! 0 a else L)).size =
      Shape.size [(if (decide (1 < n) && endpoint) = true then
      (if 0 < n then L.set! 0 a else L).set! (n - 1) b
      else if 0 < n then L.set! 0 a else L).size]) :
    ofArray [(if (decide (1 < n) && endpoint) = true then
      (if 0 < n then L.set! 0 a else L).set! (n - 1) b
      else if 0 < n then L.set! 0 a else L).size]
      (Array.map (fun x => x * sg) (if (decide (1 < n) && endpoint) = true then
      (if 0 < n then L.set! 0 a else L).set! (n - 1) b
      else if 0 < n then L.set! 0 a else L)) hr =
    ofFn [n] fun j _ => (if endpoint = true ∧ 1 < n ∧ j.headD 0 = n - 1 then b
      else if j.headD 0 = 0 then a else P (j.headD 0)) * sg := by
  subst hn
  have hsz : ((if (decide (1 < L.size) && endpoint) = true then
      (if 0 < L.size then L.set! 0 a else L).set! (L.size - 1) b
      else if 0 < L.size then L.set! 0 a else L)).size = L.size := by
    split <;> (try split) <;> simp
  apply NDArray.ext
  · simp only [shape_ofArray, shape_ofFn]; rw [hsz]
  · intro j h1 h2
    have hj : InBounds j [L.size] := by simpa using h2
    obtain ⟨i, rfl, hi⟩ : ∃ i, j = [i] ∧ i < L.size := by
      match j, hj with
      | [i], hj => exact ⟨i, rfl, hj.1⟩
    rw [getElem_ofFn, getElem_ofArray]
    simp only [flatIndex_cons_cons, size_nil, Nat.mul_one, flatIndex_nil_left, Nat.add_zero,
      Array.getElem_map, List.headD_cons]
    congr 1
    simp only [Array.set!, Bool.and_eq_true, decide_eq_true_eq]
    have hpos : 0 < L.size := by lia
    by_cases hc : 1 < L.size ∧ endpoint = true
    · simp only [hc, and_self, ↓reduceIte, hpos, true_and]
      rw [Array.getElem_setIfInBounds (by simpa using hi), Array.getElem_setIfInBounds (by simpa using hi)]
      by_cases h3 : i = L.size - 1
      · simp [h3]
      · by_cases h4 : i = 0
        · subst h4; simp [h3, Ne.symm h3]
        · simp only [Ne.symm h3, Ne.symm h4, h3, h4, ↓reduceIte]
          exact hL i hi
    · have hc' : ¬ (endpoint = true ∧ 1 < L.size ∧ i = L.size - 1) := fun h => hc ⟨h.2.1, h.1⟩
      simp only [hc, ↓reduceIte, hpos, hc']
      rw [Array.getElem_setIfInBounds (by simpa using hi)]
      by_cases h4 : i = 0
      · subst h4; simp
      · simp only [Ne.symm h4, h4, ↓reduceIte]
        exact hL i hi

/-! ### `meshgrid` -/

@[simp] theorem shape_spreadAlongImpl (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) : (spreadAlongImpl x t ax hax hN).shape = t := by
  unfold spreadAlongImpl
  dsimp only
  split <;> rfl

/-- The entries of `spreadAlongImpl`: those of the specification `spreadAlong`. -/
theorem getElem_spreadAlongImpl (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) (j : List Nat)
    (hj : InBounds j (spreadAlongImpl x t ax hax hN).shape) :
    (spreadAlongImpl x t ax hax hN)[j] =
      x.toArray[j[ax]'(spreadAlong_lt hax (by simpa using hj))]'(spreadAlong_entry_lt hax hN
        (by simpa using hj)) := by
  have hj' : InBounds j t := by simpa using hj
  have hjl : j.length = t.length := hj'.length_eq
  have hsplit : flatIndex t j = flatIndex (t.take (ax + 1)) (j.take (ax + 1)) *
      Shape.size (t.drop (ax + 1)) + flatIndex (t.drop (ax + 1)) (j.drop (ax + 1)) := by
    conv => lhs; rw [← List.take_append_drop (ax + 1) t, ← List.take_append_drop (ax + 1) j]
    exact flatIndex_append (by simp [hjl])
  have hrest := flatIndex_lt (hj'.drop (ax + 1))
  have htake : flatIndex (t.take (ax + 1)) (j.take (ax + 1)) =
      flatIndex (t.take ax) (j.take ax) * t[ax] + j[ax]'(by lia) := by
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hax,
      List.getElem?_eq_getElem (by lia)]
    exact flatIndex_append_singleton (by simp [hjl])
  have hlt := hj'.getElem_lt ax (by lia)
  have key : flatIndex t j / Shape.size (t.drop (ax + 1)) % t[ax] = j[ax]'(by lia) := by
    rw [hsplit, Nat.mul_add_div_of_lt hrest, htake, Nat.mul_add_mod_of_lt hlt]
  rw [getElem_eq_toArray]
  by_cases hB : Shape.size (t.drop (ax + 1)) = 1
  · simp only [toArray, spreadAlongImpl, hB, ↓reduceDIte, Storage.toArray_ofFn2, Array.getElem_ofFn,
      Storage.get_eq']
    rw [hB, Nat.div_one] at key
    exact getElem_congr_idx key
  · simp only [toArray, spreadAlongImpl, hB, ↓reduceDIte, Storage.toArray_ofFn2, Array.getElem_ofFn,
      Storage.get_eq']
    exact getElem_congr_idx key

/-! ### `tril` and `triu` -/

/-- The row and the column of a multi-index, in a shape with at least two axes: the position of the
row of the matrix of `j` is `(flatIndex s.dropLast j.dropLast) % s[n - 2]`, and that of its column is
`flatIndex s j % s[n - 1]`. -/
theorem flatIndex_row_col {s : Shape} (h : 2 ≤ s.length) {j : List Nat} (hj : InBounds j s) :
    flatIndex s j / s.getLast (ne_nil_of_two_le_length h) % s.getD (s.length - 2) 0 =
        j.getD (s.length - 2) 0 ∧
      flatIndex s j % s.getLast (ne_nil_of_two_le_length h) = j.getD (s.length - 1) 0 := by
  have hr := ne_nil_of_two_le_length h
  have hjl := hj.length_eq
  have hdl : s.dropLast ≠ [] := by
    intro h0; have := congrArg List.length h0; simp at this; lia
  obtain ⟨hq, hl⟩ := flatIndex_div_mod_getLast hr hj
  obtain ⟨hjdl, -, -⟩ := inBounds_dropLast_append hr hj
  obtain ⟨-, hrow⟩ := flatIndex_div_mod_getLast hdl hjdl
  rw [getLast_dropLast_eq_getD h, List.getD_getLast?_dropLast (by lia)] at hrow
  rw [List.getD_getLast?] at hl
  rw [hq, hrow, hl, hjl]
  exact ⟨rfl, rfl⟩

@[simp] theorem shape_trilImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) :
    (a.trilImpl k h).shape = a.shape := by rfl

/-- The entries of `trilImpl`: those of the specification `tril`. -/
theorem getElem_trilImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.trilImpl k h).shape) :
    (a.trilImpl k h)[j] =
      if ((j.getD (a.ndim - 1) 0 : Nat) : Int) ≤ (j.getD (a.ndim - 2) 0 : Nat) + k then
        a[j]'(by simpa using hj)
      else 0 := by
  have hj' : InBounds j a.shape := hj
  obtain ⟨hrow, hcol⟩ := flatIndex_row_col h hj'
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a)]
  simp only [toArray, trilImpl, Storage.toArray_mapRowsSame, Array.getElem_mapFinIdx,
    Storage.mapRowsEntry]
  simp only [ndim] at hrow hcol ⊢
  simp only [hrow, hcol]
  by_cases hc : ((j.getD (a.shape.length - 1) 0 : Nat) : Int) ≤ (j.getD (a.shape.length - 2) 0 : Nat) + k
  · have : j.getD (a.shape.length - 1) 0 <
        (((j.getD (a.shape.length - 2) 0 : Nat) : Int) + k + 1).toNat := by
      rw [Int.lt_toNat]; lia
    simp only [this, hc, ↓reduceIte]
  · have : ¬ j.getD (a.shape.length - 1) 0 <
        (((j.getD (a.shape.length - 2) 0 : Nat) : Int) + k + 1).toNat := by
      rw [Int.lt_toNat]; lia
    simp only [this, hc, ↓reduceIte]

@[simp] theorem shape_triuImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) :
    (a.triuImpl k h).shape = a.shape := by rfl

/-- The entries of `triuImpl`: those of the specification `triu`. -/
theorem getElem_triuImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) (j : List Nat)
    (hj : InBounds j (a.triuImpl k h).shape) :
    (a.triuImpl k h)[j] =
      if ((j.getD (a.ndim - 2) 0 : Nat) : Int) + k ≤ (j.getD (a.ndim - 1) 0 : Nat) then
        a[j]'(by simpa using hj)
      else 0 := by
  have hj' : InBounds j a.shape := hj
  obtain ⟨hrow, hcol⟩ := flatIndex_row_col h hj'
  rw [getElem_eq_toArray, getElem_eq_toArray (a := a)]
  simp only [toArray, triuImpl, Storage.toArray_mapRowsSame, Array.getElem_mapFinIdx,
    Storage.mapRowsEntry]
  simp only [ndim] at hrow hcol ⊢
  simp only [hrow, hcol]
  by_cases hc : ((j.getD (a.shape.length - 2) 0 : Nat) : Int) + k ≤ (j.getD (a.shape.length - 1) 0 : Nat)
  · have : (((j.getD (a.shape.length - 2) 0 : Nat) : Int) + k).toNat ≤
        j.getD (a.shape.length - 1) 0 := by
      rw [Int.toNat_le]; lia
    simp only [this, hc, ↓reduceIte]
  · have : ¬ (((j.getD (a.shape.length - 2) 0 : Nat) : Int) + k).toNat ≤
        j.getD (a.shape.length - 1) 0 := by
      rw [Int.toNat_le]; lia
    simp only [this, hc, ↓reduceIte]

end NDArray

end Numeric
