/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.MultiIndex.Defs
public import Numeric.NDArray.MultiIndex.Impl
public import Numeric.Properties.NDArray.MultiIndex.Impl
public import Numeric.NDArray.AdvancedIndex
public import Numeric.Properties.NDArray.AdvancedIndex
public import Numeric.Properties.NDArray.Manipulation
public import Numeric.Properties.NDArray.Broadcast
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Broadcast
import all Numeric.NDArray.Index
import all Numeric.NDArray.Join
import all Numeric.NDArray.Manipulation
import all Numeric.NDArray.Reduce
import all Numeric.NDArray.Search
import all Numeric.NDArray.Sort
import all Numeric.NDArray.AdvancedIndex
import all Numeric.NDArray.MultiIndex.Impl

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
(`getElem_takeAxes`). It is specified as a gather (`takeAxesSource`); its code, `takeAxesImpl` in
`Numeric.NDArray.MultiIndex.Impl`, is one gather along a merged axis (`take` of the flat positions
`flatPositions`, which Horner's scheme computes once per entry of `B`). The indices that the
broadcast arrays hold (`bcastIndices`) are in `Numeric.NDArray.MultiIndex.Defs`. `indexArraysCore?` resolves the other items as a basic index, moves
the indexed axes to the front when the arrays are not adjacent, and calls `takeAxes?`.
-/

public section

universe u

namespace Numeric

open Shape

namespace NDArray

variable {α : Type u} [Storage α]

/-- One step of `flatPositions`: the position `p` so far times `n`, plus the index `v` along an
axis of length `n`, counted from the end when negative. -/
@[expose, inline] def hornerStep (n : Nat) (p v : Int) : Int := p * n + (wrapIndex n v : Int)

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
@[expose] def AdvItem.prepare : AdvItem → Except String (List PItem)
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
@[expose] def prepareItems (items : List AdvItem) (ndim : Nat) : Except String (List PItem) := do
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
@[expose] def takeAxes? (c : NDArray α) (p : Nat) (xs0 : List (NDArray Int)) :
    Except String (NDArray α) :=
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
@[expose] def indexArraysCore? (a : NDArray α) (items : List AdvItem) : Except String (NDArray α) :=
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
@[expose] def indexArrays? (a : NDArray α) (items : List AdvItem) : Except String (NDArray α) :=
  if items.any (·.isArray) then a.indexArraysCore? items
  else a.index? (items.filterMap fun | .basic it => some it | _ => none)

/-- NumPy's `a[items]` with items that may include arrays. Panics where NumPy raises. -/
def indexArrays! (a : NDArray α) (items : List AdvItem) : NDArray α :=
  match a.indexArrays? items with
  | .ok b => b
  | .error e => panic! e

end NDArray

end Numeric
