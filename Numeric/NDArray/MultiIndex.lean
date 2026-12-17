/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.AdvancedIndex
public import Numeric.Spec.NDArray.AdvancedIndex
public import Numeric.Spec.NDArray.Manipulation
public import Numeric.Spec.NDArray.Broadcast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex

/-!
# Indexing with several arrays

NumPy's advanced indexing, `a[i, 1:, j]` with integer arrays `i` and `j` (or boolean arrays, which
stand for the coordinates of their true entries, and integers, which are 0-dimensional arrays once
an array is present):

* the index arrays broadcast together to a shape `B`;
* when they are adjacent in the index, the axes they index are replaced by `B` in place; otherwise
  the result starts with `B`, followed by the axes of the other items in order;
* the other items act as in basic indexing.

`takeAxes c p xs B` is the core: it replaces the adjacent axes `p, …, p + m - 1` of `c` by `B`
(`getElem_takeAxes`). It is specified as a gather (`takeAxesSource`); its code, `takeAxesImpl`, is one
gather along a merged axis (`take` of the flat positions `flatPositions`, which Horner's scheme
computes once per entry of `B`). `indexArraysCore?` resolves the other items as a basic index, moves
the indexed axes to the front when the arrays are not adjacent, and calls `takeAxes?`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

theorem broadcastCombine_of_compat : {t r : Shape} → BroadcastCompat t r →
    broadcastCombine r t = some r
  | [], [], _ => rfl
  | b :: t, a :: r, h => by
    have h1 : a = b ∨ b = 1 := by
      rcases h.1 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'
    simp only [broadcastCombine, h1, ↓reduceIte, broadcastCombine_of_compat h.2]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- Broadcasting a shape `t` that broadcasts to `r` with `r` gives `r`. -/
theorem broadcastShapes_of_broadcastsTo {t r : Shape} (h : BroadcastsTo t r) :
    broadcastShapes r t = some r := by
  have hl : max r.length t.length = r.length := by have := h.1; lia
  have hr : padLeft r r.length = r := by simp [padLeft]
  rw [broadcastShapes, hl, hr]
  exact broadcastCombine_of_compat (broadcastsTo_iff_padLeft.1 h).2

/-- One step of `flatPositions`: the position `p` so far times `n`, plus the index `v` along an
axis of length `n`, counted from the end when negative. -/
@[expose, inline] def hornerStep (n : Nat) (p v : Int) : Int := p * n + (wrapIndex n v : Int)

/-- The index along an axis of length `n` that an index array `x`, broadcast to `B`, holds at
`b ∈ B`, counted from the end when negative (`0` outside `x`). -/
@[expose] def bcastIndexAt (x : NDArray Int) (n : Nat) (b : List Nat) : Nat :=
  wrapIndex n (x.toArray.getD (flatIndex x.shape (broadcastIndex x.shape b)) 0)

/-- The steps of Horner's scheme of `flatPositions`, one broadcasting step per array, in place. -/
def hornerLoop : List (NDArray Int × Nat) → NDArray Int → NDArray Int
  | [], acc => acc
  | (x, n) :: L, acc =>
    -- Wrap the indices of `x` once (`x` is usually much smaller than the result), then add.
    hornerLoop L (zipWithSame! (fun p w => p * (n : Int) + w) acc
      (x.mapSame fun v => (wrapIndex n v : Int)))

/-- The flat positions in the shape `ns` selected by the index arrays `xs`, broadcast to `B`: the
entry at `b` is the row-major position in `ns` of the multi-index whose entry along axis `t` is the
entry of `xs[t]` at `b`, counted from the end when negative (`getElem_flatPositions`). Computed by
Horner's scheme, one broadcasting step per array, in place. -/
def flatPositions (xs : List (NDArray Int)) (ns : List Nat) (B : Shape) : NDArray Int :=
  hornerLoop (xs.zip ns) (NDArray.full B 0)

theorem shape_hornerLoop (B : Shape) : ∀ (L : List (NDArray Int × Nat)) (acc : NDArray Int),
    (∀ xn ∈ L, BroadcastsTo xn.1.shape B) → acc.shape = B → (hornerLoop L acc).shape = B
  | [], _, _, h => h
  | (x, n) :: L, acc, hL, hacc => by
    rw [hornerLoop]
    apply shape_hornerLoop B L _ (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    have hb : broadcastShapes acc.shape (x.mapSame fun v => (wrapIndex n v : Int)).shape = some B := by
      rw [hacc, shape_mapSame]; exact broadcastShapes_of_broadcastsTo (hL (x, n) List.mem_cons_self)
    exact shape_zipWithSame! _ _ _ hb

theorem getElem_hornerLoop (B : Shape) : ∀ (L : List (NDArray Int × Nat)) (acc : NDArray Int)
    (hL : ∀ xn ∈ L, BroadcastsTo xn.1.shape B) (hacc : acc.shape = B) (b : List Nat)
    (hb : InBounds b B),
    (hornerLoop L acc)[b]'(by rw [shape_hornerLoop B L acc hL hacc]; exact hb) =
      acc[b]'(by rw [hacc]; exact hb) * Shape.size (L.map (·.2)) +
        flatIndex (L.map (·.2)) (L.map fun xn => bcastIndexAt xn.1 xn.2 b)
  | [], acc, _, hacc, b, hb => by simp [hornerLoop]
  | (x, n) :: L, acc, hL, hacc, b, hb => by
    have hxB := hL (x, n) List.mem_cons_self
    have hbr : broadcastShapes acc.shape (x.mapSame fun v => (wrapIndex n v : Int)).shape =
        some B := by
      rw [hacc, shape_mapSame]; exact broadcastShapes_of_broadcastsTo hxB
    have hacc' : (zipWithSame! (fun p w => p * (n : Int) + w) acc
        (x.mapSame fun v => (wrapIndex n v : Int))).shape = B := by
      rw [shape_zipWithSame! _ _ _ hbr]
    have ih := getElem_hornerLoop B L _ (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hacc' b hb
    simp only [hornerLoop]
    rw [ih, getElem_zipWithSame! _ _ _ hbr, getElem_mapSame]
    have hbi : InBounds b acc.shape := by rw [hacc]; exact hb
    have hx := inBounds_broadcastIndex hxB hb
    rw [_root_.getElem_congr_idx (c := acc) (broadcastIndex_self hbi)]
    have hentry : x[broadcastIndex x.shape b]'hx =
        x.toArray.getD (flatIndex x.shape (broadcastIndex x.shape b)) 0 := by
      rw [getElem_eq_toArray, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (flatIndex_lt_size_toArray hx), Option.getD_some]
    simp only [shape_mapSame, hentry, List.map_cons, size_cons, flatIndex_cons_cons,
      bcastIndexAt]
    push_cast
    rw [Int.add_mul, Int.mul_assoc, Int.add_assoc]

theorem shape_flatPositions (xs : List (NDArray Int)) (ns : List Nat) (B : Shape)
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) : (flatPositions xs ns B).shape = B := by
  rw [flatPositions]
  exact shape_hornerLoop B _ _ (fun xn hxn => hB _ (List.of_mem_zip hxn).1) (by simp [full])

/-- The entries of `flatPositions`: row-major positions in `ns`. -/
theorem getElem_flatPositions (xs : List (NDArray Int)) (ns : List Nat) (B : Shape)
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) (b : List Nat)
    (hb : InBounds b (flatPositions xs ns B).shape) :
    (flatPositions xs ns B)[b] = (flatIndex ((xs.zip ns).map (·.2))
      ((xs.zip ns).map fun xn => bcastIndexAt xn.1 xn.2 b) : Int) := by
  have hb' : InBounds b B := by rwa [shape_flatPositions xs ns B hB] at hb
  have := getElem_hornerLoop B (xs.zip ns) (NDArray.full B 0)
    (fun xn hxn => hB _ (List.of_mem_zip hxn).1) (by simp [full]) b hb'
  refine this.trans ?_
  have h0 : (NDArray.full B (0 : Int))[b]'(by simp [full]; exact hb') = 0 := by
    rw [getElem_eq_toArray]; simp [full, NDArray.toArray]
  rw [h0]
  simp

theorem mem_toList_of_bcast {x : NDArray Int} {B : Shape} (h : BroadcastsTo x.shape B) {b : List Nat}
    (hb : InBounds b B) :
    x.toArray.getD (flatIndex x.shape (broadcastIndex x.shape b)) 0 ∈ x.toList := by
  have hx := inBounds_broadcastIndex h hb
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (flatIndex_lt_size_toArray hx),
    Option.getD_some, toList]
  exact Array.getElem_mem_toList _

/-- Every flat position lies in `[0, size ns)` when the index arrays hold valid indices. -/
theorem flatPositions_valid (xs : List (NDArray Int)) (ns : List Nat) (B : Shape)
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) (hlen : xs.length = ns.length)
    (hin : ∀ (t : Nat) (ht : t < xs.length), IndicesIn xs[t] (ns[t]'(hlen ▸ ht))) :
    IndicesIn (flatPositions xs ns B) (Shape.size ns) := by
  intro v hv
  rw [toList, Array.mem_toList_iff, Array.mem_iff_getElem] at hv
  obtain ⟨k, hk, rfl⟩ := hv
  have hs := shape_flatPositions xs ns B hB
  have hkB : k < Shape.size B := by rw [size_toArray, hs] at hk; exact hk
  have hu' : InBounds (unflattenIndex B k) B := inBounds_unflattenIndex hkB
  have hu : InBounds (unflattenIndex B k) (flatPositions xs ns B).shape := by rw [hs]; exact hu'
  have e := getElem_flatPositions xs ns B hB _ hu
  have hf : flatIndex (flatPositions xs ns B).shape (unflattenIndex B k) = k := by
    rw [hs, flatIndex_unflattenIndex hkB]
  rw [getElem_eq_toArray, _root_.getElem_congr_idx hf] at e
  rw [e]
  have hm : (xs.zip ns).map (·.2) = ns := by simp [List.map_snd_zip, hlen]
  have hin' : InBounds ((xs.zip ns).map fun xn => bcastIndexAt xn.1 xn.2
      (unflattenIndex B k)) ((xs.zip ns).map (·.2)) := by
    refine inBounds_iff.2 ⟨by simp, fun t ht => ?_⟩
    simp only [List.length_map, List.length_zip] at ht
    have ht1 : t < xs.length := by lia
    simp only [List.getElem_map, List.getElem_zip, bcastIndexAt]
    have hmem := mem_toList_of_bcast (hB _ (List.getElem_mem ht1)) hu'
    have := hin t ht1 _ hmem
    exact wrapIndex_lt this.1 this.2
  have hlt := flatIndex_lt hin'
  rw [hm] at hlt
  constructor <;> lia

theorem size_three (c : NDArray α) (p m : Nat) :
    Shape.size [Shape.size (c.shape.take p), Shape.size ((c.shape.drop p).take m),
      Shape.size (c.shape.drop (p + m))] = c.shape.size := by
  conv => rhs; rw [← List.take_append_drop p c.shape, ← List.take_append_drop m (c.shape.drop p)]
  simp only [size_cons, size_nil, Nat.mul_one, size_append, List.drop_drop]

/-- The indices that the arrays `xs`, broadcast to `B`, hold at `b ∈ B`, along the axes of lengths
`ns`, counted from the end when negative. -/
@[expose] def bcastIndices (xs : List (NDArray Int)) (ns : List Nat) (b : List Nat) : List Nat :=
  (xs.zip ns).map fun xn => bcastIndexAt xn.1 xn.2 b

theorem inBounds_bcastIndices {xs : List (NDArray Int)} {ns : List Nat} {B : Shape}
    (hB : ∀ x ∈ xs, BroadcastsTo x.shape B) (hlen : xs.length = ns.length)
    (hin : ∀ (t : Nat) (ht : t < xs.length), IndicesIn xs[t] (ns[t]'(hlen ▸ ht))) {b : List Nat}
    (hb : InBounds b B) : InBounds (bcastIndices xs ns b) ns := by
  refine inBounds_iff.2 ⟨by simp [bcastIndices, hlen], fun t ht => ?_⟩
  simp only [bcastIndices, List.length_map, List.length_zip] at ht
  have ht1 : t < xs.length := by lia
  simp only [bcastIndices, List.getElem_map, List.getElem_zip, bcastIndexAt]
  have hmem := mem_toList_of_bcast (hB _ (List.getElem_mem ht1)) hb
  have := hin t ht1 _ hmem
  exact wrapIndex_lt this.1 this.2

theorem shape_split (s : Shape) (p m : Nat) : s.take p ++ (s.drop p).take m ++ s.drop (p + m) = s := by
  rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem toArray_getElem_eq (a : NDArray α) {k : Nat} (hk : k < a.shape.size) :
    a.toArray[k]'(by rw [size_toArray]; exact hk) =
      a[unflattenIndex a.shape k]'(inBounds_unflattenIndex hk) := by
  rw [getElem_eq_toArray]
  exact getElem_congr_idx (flatIndex_unflattenIndex hk).symm

/-- `take` along the middle axis of an array of shape `[n₀, n₁, n₂]`, as a position in its buffer. -/
theorem getElem_take_mid (y : NDArray α) (pos : NDArray Int) (h1 : 1 < y.ndim)
    (h2 : IndicesIn pos (y.shape.getD 1 0)) {n₀ n₁ n₂ : Nat} (hy : y.shape = [n₀, n₁, n₂])
    {i₀ i₂ : Nat} {bb : List Nat} (hi₀ : i₀ < n₀) (hbb : InBounds bb pos.shape) (hi₂ : i₂ < n₂)
    (hj : InBounds ([i₀] ++ (bb ++ [i₂])) (y.take pos 1 h1 h2).shape) :
    (y.take pos 1 h1 h2)[[i₀] ++ (bb ++ [i₂])] =
      y.toArray[(i₀ * n₁ + wrapIndex n₁ pos[bb]) * n₂ + i₂]'(by
        have hw : wrapIndex n₁ pos[bb] < n₁ := by
          have hm : pos[bb] ∈ pos.toList := by
            rw [getElem_eq_toArray, toList]; exact Array.getElem_mem_toList _
          have := h2 _ hm
          rw [hy] at this
          exact wrapIndex_lt this.1 this.2
        rw [size_toArray, hy]
        simp only [size_cons, size_nil, Nat.mul_one]
        have := Nat.mul_add_lt_mul_of_lt_of_lt' (Nat.mul_add_lt_mul_of_lt_of_lt' hi₀ hw) hi₂
        rwa [Nat.mul_assoc] at this) := by
  rw [getElem_take]
  have hl : bb.length = pos.ndim := hbb.length_eq
  rw [getElem_eq_toArray]
  have hd : ([i₀] ++ (bb ++ [i₂])).drop 1 = bb ++ [i₂] := rfl
  have ht : (bb ++ [i₂]).take pos.ndim = bb := by rw [← hl]; simp
  have hdd : ([i₀] ++ (bb ++ [i₂])).drop (1 + pos.ndim) = [i₂] := by
    rw [← hl, Nat.add_comm, ← List.drop_drop]; simp
  have htk : ([i₀] ++ (bb ++ [i₂])).take 1 = [i₀] := rfl
  apply _root_.getElem_congr_idx
  simp only [hd, ht, hdd, htk, hy]
  simp only [List.singleton_append, List.getD_cons_succ, List.getD_cons_zero, flatIndex_cons_cons,
    size_cons, size_nil, Nat.mul_one]
  generalize wrapIndex n₁ pos[bb] = w
  simp only [flatIndex, Nat.add_zero]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The multi-index of `c` that `takeAxes c p xs B` reads at `j`: `j` with its coordinates `b` along
the axes `p, …, p + B.length - 1` replaced by the indices that the arrays `xs` hold at `b`
(`bcastIndices`), along axes of the lengths `K`. -/
@[expose] def takeAxesSource (p : Nat) (xs : List (NDArray Int)) (K B : Shape) (j : List Nat) :
    List Nat :=
  j.take p ++ bcastIndices xs K ((j.drop p).take B.length) ++ j.drop (p + B.length)

theorem takeAxesSource_append {p : Nat} {xs : List (NDArray Int)} {K B : Shape} {jp b jq : List Nat}
    (hjp : jp.length = p) (hb : b.length = B.length) :
    takeAxesSource p xs K B (jp ++ b ++ jq) = jp ++ bcastIndices xs K b ++ jq := by
  have e : p + B.length = (jp ++ b).length := by simp [hjp, hb]
  have h1 : (jp ++ b ++ jq).take p = jp := by rw [List.append_assoc, List.take_left' hjp]
  have h2 : ((jp ++ b ++ jq).drop p).take B.length = b := by
    rw [List.append_assoc, List.drop_left' hjp, List.take_left' hb]
  have h3 : (jp ++ b ++ jq).drop (p + B.length) = jq := by rw [e, List.drop_left]
  rw [takeAxesSource, h1, h2, h3]

/-- A multi-index of the shape of `takeAxes`, in its three parts. -/
theorem inBounds_split_takeAxes {c : NDArray α} {p n : Nat} {B : Shape} (hp : p + n ≤ c.ndim)
    {j : List Nat} (hj : InBounds j (c.shape.take p ++ B ++ c.shape.drop (p + n))) :
    InBounds (j.take p) (c.shape.take p) ∧ InBounds ((j.drop p).take B.length) B ∧
      InBounds (j.drop (p + B.length)) (c.shape.drop (p + n)) := by
  have hpl : p + n ≤ c.shape.length := hp
  have hjl := hj.length_eq
  simp only [List.length_append, List.length_take, List.length_drop] at hjl
  have hl : (j.take p ++ (j.drop p).take B.length).length = (c.shape.take p ++ B).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; lia
  rw [← shape_split j p B.length] at hj
  have h12 := hj.append_left hl
  exact ⟨h12.append_left (by simp only [List.length_take]; lia),
    h12.append_right (by simp only [List.length_take]; lia), hj.append_right hl⟩

theorem inBounds_takeAxesSource {c : NDArray α} {p : Nat} {xs : List (NDArray Int)} {B : Shape}
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia)))
    {j : List Nat} (hj : InBounds j (c.shape.take p ++ B ++ c.shape.drop (p + xs.length))) :
    InBounds (takeAxesSource p xs ((c.shape.drop p).take xs.length) B j) c.shape := by
  have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
    simp [ndim] at hp ⊢; lia
  obtain ⟨hjp, hb, hjq⟩ := inBounds_split_takeAxes hp hj
  have := inBounds_append (inBounds_append hjp (inBounds_bcastIndices hB hK hin hb)) hjq
  rwa [shape_split] at this

/-- `take` of the adjacent axes `p, …, p + m - 1` of `c` by the index arrays `xs` (one per axis),
broadcast to `B`: the result has the shape of `c` with those axes replaced by `B`, and its entry at
`jp ++ b ++ jq` is the entry of `c` at `jp ++ w ++ jq`, where `w[t]` is the entry of `xs[t]` at `b`
counted from the end when negative (`takeAxesSource`, `getElem_takeAxes`). This is the
specification; the code is `takeAxesImpl` (`takeAxes_eq_takeAxesImpl`). -/
@[expose] noncomputable def takeAxes (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    NDArray α :=
  c.gather (c.shape.take p ++ B ++ c.shape.drop (p + xs.length))
    (takeAxesSource p xs ((c.shape.drop p).take xs.length) B)
    fun _ hj => inBounds_takeAxesSource hp hB hin hj

/-- `takeAxes`, as one gather along a merged axis: the take of the flat positions `flatPositions`
along the middle axis of `c` reshaped to three axes. -/
@[specialize] def takeAxesImpl (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    NDArray α :=
  let K := (c.shape.drop p).take xs.length
  let pos := flatPositions xs K B
  let y := c.reshape [Shape.size (c.shape.take p), Shape.size K,
    Shape.size (c.shape.drop (p + xs.length))] (size_three c p xs.length)
  let z := y.take pos 1 (by simp [y, ndim]) (by
    have := flatPositions_valid xs K B hB (by simp [K, ndim] at hp ⊢; lia) hin
    simpa [y] using this)
  z.reshape (c.shape.take p ++ B ++ c.shape.drop (p + xs.length)) (by
    simp only [shape_take, z, y, shape_reshape, takeShape, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, size_append, size_cons, size_nil, Nat.mul_one, pos,
      shape_flatPositions xs K B hB]
    rw [Nat.mul_assoc])

@[simp] theorem shape_takeAxesImpl (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia))) :
    (c.takeAxesImpl p xs B hp hB hin).shape = c.shape.take p ++ B ++ c.shape.drop (p + xs.length) := by
  rfl

/-- The entries of `takeAxesImpl`: the entry at `jp ++ b ++ jq` is the entry of `c` at
`jp ++ w ++ jq`, where `w` holds the indices of the arrays `xs` at `b`, counted from the end when
negative. -/
theorem getElem_takeAxesImpl (c : NDArray α) (p : Nat) (xs : List (NDArray Int)) (B : Shape)
    (hp : p + xs.length ≤ c.ndim) (hB : ∀ x ∈ xs, BroadcastsTo x.shape B)
    (hin : ∀ (t : Nat) (ht : t < xs.length),
      IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by simp [ndim] at hp ⊢; lia)))
    {jp b jq : List Nat} (hjp : InBounds jp (c.shape.take p)) (hb : InBounds b B)
    (hjq : InBounds jq (c.shape.drop (p + xs.length))) :
    (c.takeAxesImpl p xs B hp hB hin)[jp ++ b ++ jq]'(by
        rw [shape_takeAxesImpl]; exact inBounds_append (inBounds_append hjp hb) hjq) =
      c[jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq]'(by
        have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
          simp [ndim] at hp ⊢; lia
        have := inBounds_append (inBounds_append hjp (inBounds_bcastIndices hB hK hin hb)) hjq
        rwa [shape_split] at this) := by
  have hK : xs.length = ((c.shape.drop p).take xs.length).length := by
    simp [ndim] at hp ⊢; lia
  have hw := inBounds_bcastIndices hB hK hin hb
  -- The positions in the buffer of `c`.
  have hfP := flatIndex_lt hjp
  have hfQ := flatIndex_lt hjq
  have hfK := flatIndex_lt hw
  have hfB := flatIndex_lt hb
  have hjpl := hjp.length_eq
  have hbl := hb.length_eq
  have hwl := hw.length_eq
  -- The entry of the flat positions at `b`.
  have hpos : (flatPositions xs ((c.shape.drop p).take xs.length) B)[b]'(by
      rw [shape_flatPositions _ _ B hB]; exact hb) =
      (flatIndex ((c.shape.drop p).take xs.length)
        (bcastIndices xs ((c.shape.drop p).take xs.length) b) : Int) := by
    have hm : (xs.zip ((c.shape.drop p).take xs.length)).map (·.2) =
        (c.shape.drop p).take xs.length := List.map_snd_zip (by lia)
    rw [getElem_flatPositions _ _ B hB, hm]
    rfl
  -- The right-hand side as a position in the buffer of `c`.
  rw [getElem_eq_toArray (a := c)]
  have hc : flatIndex c.shape (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq) =
      (flatIndex (c.shape.take p) jp * Shape.size ((c.shape.drop p).take xs.length) +
        flatIndex ((c.shape.drop p).take xs.length)
          (bcastIndices xs ((c.shape.drop p).take xs.length) b)) *
        Shape.size (c.shape.drop (p + xs.length)) + flatIndex (c.shape.drop (p + xs.length)) jq := by
    calc flatIndex c.shape (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq)
        = flatIndex (c.shape.take p ++ (c.shape.drop p).take xs.length ++ c.shape.drop (p + xs.length))
            (jp ++ bcastIndices xs ((c.shape.drop p).take xs.length) b ++ jq) := by
          rw [shape_split]
      _ = _ := by
          rw [flatIndex_append (by simp only [List.length_append, hjpl, hwl]),
            flatIndex_append hjpl]
  rw [_root_.getElem_congr_idx hc]
  -- The left-hand side: the final reshape keeps the buffer of the `take`.
  rw [getElem_eq_toArray]
  simp only [takeAxesImpl, toArray_reshape, shape_reshape]
  -- The position in the buffer of the `take`, as an entry of it.
  have hflat : flatIndex (c.shape.take p ++ B ++ c.shape.drop (p + xs.length)) (jp ++ b ++ jq) =
      flatIndex ([Shape.size (c.shape.take p)] ++ (B ++ [Shape.size (c.shape.drop (p + xs.length))]))
        ([flatIndex (c.shape.take p) jp] ++ (b ++ [flatIndex (c.shape.drop (p + xs.length)) jq])) := by
    rw [flatIndex_append (by simp [hjpl, hbl]), flatIndex_append hjpl]
    simp only [List.singleton_append, flatIndex_cons_cons, size_append, size_cons, size_nil,
      Nat.mul_one, flatIndex_append hbl]
    simp only [flatIndex, Nat.add_zero]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  rw [_root_.getElem_congr_idx hflat, toArray_getElem_eq]
  rotate_left
  · simp only [shape_take, shape_reshape, shape_flatPositions _ _ B hB, takeShape]
    exact flatIndex_lt (inBounds_append ⟨hfP, trivial⟩ (inBounds_append hb ⟨hfQ, trivial⟩))
  have hin3 : InBounds ([flatIndex (c.shape.take p) jp] ++
      (b ++ [flatIndex (c.shape.drop (p + xs.length)) jq])) ([Shape.size (c.shape.take p)] ++
        (B ++ [Shape.size (c.shape.drop (p + xs.length))])) :=
    inBounds_append ⟨hfP, trivial⟩ (inBounds_append hb ⟨hfQ, trivial⟩)
  simp only [shape_take, shape_reshape, shape_flatPositions _ _ B hB, takeShape,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    unflattenIndex_flatIndex hin3]
  rw [getElem_take_mid _ _ _ _ (shape_reshape _ _ _) hfP
    (by rw [shape_flatPositions _ _ B hB]; exact hb) hfQ]
  simp only [toArray_reshape]
  apply _root_.getElem_congr_idx
  rw [hpos]
  generalize flatIndex ((c.shape.drop p).take xs.length)
    (bcastIndices xs ((c.shape.drop p).take xs.length) b) = k
  have hk : ¬ ((k : Int) < 0) := by lia
  simp [wrapIndex, hk]

/-- The code of `takeAxes` computes `takeAxes`. -/
@[csimp] theorem takeAxes_eq_takeAxesImpl : @takeAxes = @takeAxesImpl := by
  funext α _ c p xs B hp hB hin
  apply NDArray.ext (by rw [shape_takeAxesImpl]; rfl)
  intro j hj1 hj2
  have hj : InBounds j (c.shape.take p ++ B ++ c.shape.drop (p + xs.length)) := hj1
  obtain ⟨hjp, hb, hjq⟩ := inBounds_split_takeAxes hp hj
  have e : j = j.take p ++ (j.drop p).take B.length ++ j.drop (p + B.length) :=
    (shape_split j p B.length).symm
  rw [getElem_congr e hj1, getElem_congr e hj2, getElem_takeAxesImpl c p xs B hp hB hin hjp hb hjq]
  simp only [takeAxes, getElem_gather]
  refine getElem_congr ?_ _
  exact takeAxesSource_append (by rw [hjp.length_eq]; simp [ndim] at hp ⊢; lia) hb.length_eq

end NDArray

/-! ### Items of an index with arrays -/

/-- An item of NumPy's index: a basic item (an integer, a slice, an ellipsis or `newaxis`), an
array of integers, or a boolean array, which stands for the coordinates of its true entries. -/
inductive AdvItem where
  | basic (it : IndexItem)
  | array (ind : NDArray Int)
  | mask (m : NDArray Bool)

/-- An item of an index with arrays, prepared: a slice, `newaxis`, an integer array indexing one
axis, or `sep`, the trace of an ellipsis, which consumes no axis but separates arrays (NumPy counts
the ellipsis when it decides whether the arrays are adjacent, even when it stands for no axis). -/
inductive PItem where
  | slice (s : Slice)
  | newaxis
  | sep
  /-- An array of indices along one axis; for an axis of a boolean array, the length that the axis
  must have. -/
  | arr (ind : NDArray Int) (len : Option Nat)
  /-- An integer, which acts as a 0-dimensional array of indices but is always checked against the
  length of its axis (NumPy checks arrays only when they select something). -/
  | int (i : Int)

/-- Whether an item is an array. -/
@[expose] def AdvItem.isArray : AdvItem → Bool
  | .array _ | .mask _ => true
  | .basic _ => false

/-- The prepared items of one item of an index with arrays, the ellipsis left as `sep`: integers
and 0-dimensional integer arrays become `int` items, and a boolean array the arrays of the
coordinates of its true entries. -/
def AdvItem.prepare : AdvItem → Except String (List PItem)
  | .basic (.int i) => .ok [.int i]
  | .basic (.slice s) => .ok [.slice s]
  | .basic .newaxis => .ok [.newaxis]
  | .basic .ellipsis => .ok [.sep]
  | .array ind => if h : ind.shape = [] then .ok [.int (ind.item h)] else .ok [.arr ind none]
  | .mask m =>
    if m.ndim = 0 then .error "0-dimensional boolean indices are not supported"
    else .ok (((NDArray.nonzeroBy id m).zip m.shape).map fun (c, n) => .arr (c.map Int.ofNat) (some n))

/-- Whether a prepared item consumes an axis of the array. -/
@[expose] def PItem.consumes : PItem → Bool
  | .slice _ | .arr _ _ | .int _ => true
  | .newaxis | .sep => false

/-- Whether a prepared item is the trace of an ellipsis. -/
@[expose] def PItem.isSep : PItem → Bool
  | .sep => true
  | _ => false

/-- Whether a prepared item is an array. -/
@[expose] def PItem.isArr : PItem → Bool
  | .arr _ _ | .int _ => true
  | _ => false

/-- The prepared items of an index with arrays, for an array with `ndim` axes: the ellipsis, or the
end of the index when there is none, stands for the full slices of the axes that no item consumes. -/
def prepareItems (items : List AdvItem) (ndim : Nat) : Except String (List PItem) := do
  let ps := (← items.mapM AdvItem.prepare).flatten
  let consumed := ps.countP (·.consumes)
  if consumed > ndim then .error "too many indices for array"
  else
    let fill := List.replicate (ndim - consumed) (PItem.slice {})
    match ps.countP (·.isSep) with
    | 0 => .ok (ps ++ fill)
    | 1 => .ok (ps.flatMap fun | PItem.sep => PItem.sep :: fill | it => [it])
    | _ => .error "an index can only have a single ellipsis ('...')"

/-- The basic index of the prepared items: arrays become full slices, and `sep` disappears. -/
@[expose] def basicItems (ps : List PItem) : List IndexItem :=
  ps.filterMap fun
    | .slice s => some (.slice s)
    | .newaxis => some .newaxis
    | .sep => none
    | .arr _ _ | .int _ => some (.slice {})

/-- The arrays of the prepared items, with the axes they index in the result of the basic index of
`basicItems`, from axis `k` on. -/
@[expose] def arrAxes : List PItem → Nat → List (NDArray Int × Nat)
  | [], _ => []
  | .sep :: ps, k => arrAxes ps k
  | .arr ind _ :: ps, k => (ind, k) :: arrAxes ps (k + 1)
  | .int i :: ps, k => (NDArray.scalar i, k) :: arrAxes ps (k + 1)
  | _ :: ps, k => arrAxes ps (k + 1)

/-- The integers of the prepared items, with the axes they index in the result of the basic index
of `basicItems`, from axis `k` on. -/
@[expose] def intAxes : List PItem → Nat → List (Int × Nat)
  | [], _ => []
  | .sep :: ps, k => intAxes ps k
  | .int i :: ps, k => (i, k) :: intAxes ps (k + 1)
  | _ :: ps, k => intAxes ps (k + 1)

/-- The axes indexed by the axes of boolean arrays, in the result of the basic index of `basicItems`
from axis `k` on, with the lengths of the boolean arrays: each must be the length of its axis, or
`0` (NumPy accepts an axis of length `0` against any axis, as `maskCompatible`). -/
@[expose] def maskAxes : List PItem → Nat → List (Nat × Nat)
  | [], _ => []
  | .sep :: ps, k => maskAxes ps k
  | .arr _ (some n) :: ps, k => (k, n) :: maskAxes ps (k + 1)
  | _ :: ps, k => maskAxes ps (k + 1)

/-- Whether the arrays of the prepared items are adjacent: no other item stands between two of
them. -/
@[expose] def arrsAdjacent (ps : List PItem) : Bool :=
  let rest := (ps.dropWhile (!·.isArr)).dropWhile (·.isArr)
  !rest.any (·.isArr)

/-- The shape to which arrays broadcast together, if they do. -/
@[expose] def broadcastAll : List Shape → Option Shape
  | [] => some []
  | s :: ss => (broadcastAll ss).bind (broadcastShapes s)

namespace NDArray

variable {α : Type u} [Storage α]

/-- The last step of `indexArraysCore?`: `takeAxes` of the arrays `xs`, which index the adjacent axes
`p, …` of `c`, after the checks that NumPy makes. When the arrays select nothing, NumPy does not
check their indices: they are replaced by arrays of shape `B` without entries, which give the same
(empty) result. -/
def takeAxes? (c : NDArray α) (p : Nat) (xs0 : List (NDArray Int)) : Except String (NDArray α) :=
  match broadcastAll (xs0.map (·.shape)) with
  | none => .error s!"shape mismatch: indexing arrays could not be broadcast together with shapes {xs0.map (·.shape)}"
  | some B =>
    let xs : List (NDArray Int) := if B.size = 0 then xs0.map fun _ => NDArray.full B 0 else xs0
    if hp : p + xs.length ≤ c.ndim then
      if hB : ∀ x ∈ xs, BroadcastsTo x.shape B then
        if hin : ∀ (t : Nat) (ht : t < xs.length),
            IndicesIn xs[t] (((c.shape.drop p).take xs.length)[t]'(by
              simp [ndim] at hp ⊢; lia)) then
          .ok (c.takeAxes p xs B hp hB hin)
        else .error "index out of bounds"
      else .error "shape mismatch: indexing arrays could not be broadcast together"
    else .error "too many indices for array"

/-- NumPy's indexing with arrays, `a[items]` with at least one integer or boolean array among the
items (`indexArrays?` below does basic indexing otherwise): see the module docstring. Returns an error
where NumPy raises: invalid basic items, indices out of range, boolean arrays that do not match their
axes, arrays that do not broadcast together, and 0-dimensional boolean arrays, which NumPy accepts and
Numeric does not support. -/
def indexArraysCore? (a : NDArray α) (items : List AdvItem) : Except String (NDArray α) :=
  match prepareItems items a.ndim with
  | .error e => .error e
  | .ok ps =>
  match h : resolveIndex (basicItems ps) a.shape with
  | .error e => .error e
  | .ok ops =>
    -- `indexImpl` copies nothing when the basic part selects every entry in place (as in `a[i, j]`
    -- or `a[:, j]`).
    let c := a.index ops (resolveIndex_valid h)
    if !(maskAxes ps 0).all fun (k, n) => c.shape.getD k 0 == n || n == 0 then
      .error "boolean index did not match indexed array"
    else if !(intAxes ps 0).all fun (i, k) => (normalizeIndex (c.shape.getD k 0) i).isSome then
      .error "index out of bounds"
    else
    let pairs := arrAxes ps 0
    let ks := pairs.map (·.2)
    let xs := pairs.map (·.1)
    if arrsAdjacent ps then c.takeAxes? (ks.headD 0) xs
    else
      -- Move the indexed axes to the front.
      let perm := ks ++ (List.range c.ndim).filter (· ∉ ks)
      if hperm : IsPermutation perm c.ndim then (c.permuteDims perm hperm).takeAxes? 0 xs
      else .error "invalid index"

/-- NumPy's `a[items]` with items that may include integer and boolean arrays: basic indexing
(`index?`) when there is no array, and indexing with arrays (`indexArraysCore?`) otherwise. -/
def indexArrays? (a : NDArray α) (items : List AdvItem) : Except String (NDArray α) :=
  if items.any (·.isArray) then a.indexArraysCore? items
  else a.index? (items.filterMap fun | .basic it => some it | _ => none)

/-- NumPy's `a[items]` with items that may include arrays. Panics where NumPy raises. -/
def indexArrays! (a : NDArray α) (items : List AdvItem) : NDArray α :=
  match a.indexArrays? items with
  | .ok b => b
  | .error e => panic! e

end NDArray

end Numeric
