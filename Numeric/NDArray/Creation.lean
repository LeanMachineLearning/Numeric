/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join
public import Numeric.Cast
public import Numeric.Scalar.Float
public import Numeric.Scalar.Ops

/-!
# Creation functions

The array API's creation functions that are not in `Numeric.NDArray.Basic`:

* `empty`, `emptyLike`, `fullLike`, `zerosLike`, `onesLike`;
* `arange?` (integer arguments) and `arangeFloat?` (floating-point arguments), which compute their
  length and their entries as NumPy does (`arangeFill`);
* `linspace`, with NumPy's floating-point computation (`linspaceAt`);
* `meshgrid`, with the indexings `xy` and `ij`;
* `tril` and `triu`, on the last two axes.

`arangeFill`, `linspace`, `geomspace?`, `spreadAlong` (the arrays of `meshgrid`), `tril` and
`triu` are specifications: `ofFn` with each entry the floating-point expression that the code
computes. Their code is a `*Impl` twin (buffer loops, with the quantities shared by all entries
computed once), which a `@[csimp]` theorem substitutes in compiled code. The other functions are
compositions of specifications, exposed so that the kernel evaluates them.

The properties are in `Numeric.Properties.NDArray.Creation`.
-/

public section

universe u v

namespace Numeric

open Shape

/-! ### The length of `arange` -/

/-- `2 ^ 63` as a float. -/
@[expose] def twoPow63 : Float := Float.ofBits 0x43E0000000000000

/-- The floating-point number nearest to `a / b` (ties to even), for positive natural numbers `a`
and `b` whose quotient is a normal float (`a` and `b` below `2 ^ 64` suffice). This is Python's true
division of integers, which NumPy uses to compute the length of `arange`.

The quotient is computed with 55 or 56 bits; its last bit is then set when the remainder is not zero.
The conversion of that integer to a float discards at least two bits, of which the last one only
records whether the quotient was exact, so it rounds as the exact quotient would. -/
@[expose] def natDivFloat (a b : Nat) : Float :=
  let k : Int := 55 - ((a.log2 : Int) - b.log2)
  let num := if 0 ≤ k then a <<< k.toNat else a
  let den := if 0 ≤ k then b else b <<< (-k).toNat
  let q := num / den
  let q := if num % den = 0 then q else q ||| 1
  q.toUInt64.toFloat.scaleB (-k)

/-- Python's true division `a / b` of integers: the floating-point number nearest to the quotient,
for nonzero `b` and `a`, `b` in the range of `int64`. -/
@[expose] def intDivFloat (a b : Int) : Float :=
  let q := natDivFloat a.natAbs b.natAbs
  if (a < 0) = (b < 0) then q else -q

/-- The length of `arange` from `v = (stop - start) / step`, as NumPy's `_arange_safe_ceil_to_intp`:
`ceil v`, or `0` if it is negative. `none` where NumPy raises: for NaN, and beyond `2 ^ 63`.
For `ceil v = 2 ^ 63`, NumPy's conversion to a C integer overflows to a negative number on x86-64,
and its result is empty: so is this one. -/
@[expose] def arangeCeil? (v : Float) : Option Nat :=
  let c := v.ceil
  if c.isNaN then none
  else if c < -twoPow63 ∨ twoPow63 < c then none
  else if c ≤ 0 ∨ c == twoPow63 then some 0
  else some c.toUInt64.toNat

/-- The length of `arange(start, stop, step)` for floating-point arguments, as NumPy's
`_calc_length`: `ceil ((stop - start) / step)`, at least `0`. When the quotient underflows to `0`
(or `step` is infinite) while `stop ≠ start`, the length is `1`, or `0` if the quotient is `-0.0`.
`none` where NumPy raises: for `step = 0`, a NaN quotient, or a length beyond `2 ^ 63`. -/
@[expose] def arangeLengthFloat? (start stop step : Float) : Option Nat :=
  if step == 0 then none
  else
    let d := stop - start
    let v := d / step
    if v == 0 && !(d == 0) then some (if Float.signbit v then 0 else 1)
    else arangeCeil? v

/-- `x` is in the range of `int64`. -/
@[expose] def InInt64Range (x : Int) : Prop := -2 ^ 63 ≤ x ∧ x < 2 ^ 63

instance (x : Int) : Decidable (InInt64Range x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The length of `arange(start, stop, step)` for integer arguments, as NumPy's `_calc_length`:
the ceiling of the floating-point number nearest to `(stop - start) / step` (Python's true division),
at least `0`. `none` where NumPy raises: for `step = 0` or a length beyond `2 ^ 63`, and for an
argument outside the range of `int64`, for which NumPy uses another data type. -/
@[expose] def arangeLengthInt? (start stop step : Int) : Option Nat :=
  if step = 0 ∨ ¬ (InInt64Range start ∧ InInt64Range stop ∧ InInt64Range step) then none
  else if stop = start then some 0
  else arangeCeil? (intDivFloat (stop - start) step)

/-- The position `i`, converted to the element type as NumPy converts its C index (`npy_intp`). -/
@[expose, inline] def castIdx {α : Type} [CastTarget α] (i : Nat) : α :=
  CastTarget.ofInt64 (Int64.ofNat i)

/-- The entry `i` of `arangeFill idx n x0 x1`: `x0`, `x1`, then `x0 + idx i * (x1 - x0)`. -/
@[expose] def arangeValue {α : Type u} [Add α] [Sub α] [Mul α] (idx : Nat → α) (x0 x1 : α)
    (i : Nat) : α :=
  if i = 0 then x0 else if i = 1 then x1 else x0 + idx i * (x1 - x0)

/-! ### Building the entries of `linspace` -/

/-- The entry `i` of `linspace start stop num endpoint`, as NumPy computes it: with
`div = num - 1` (or `num` without the endpoint), `delta = stop - start` and `step = delta / div`,
the entry is `i * step + start`; when `step` is zero (`delta` is tiny), it is
`i / div * delta + start`; when `div ≤ 0`, it is `i * delta + start`. With the endpoint, the last
entry is `stop`. -/
@[expose] def linspaceAt {α : Type} [CastTarget α] [Add α] [Sub α] [Mul α] [Div α] [BEq α] [Zero α]
    (start stop : α) (num : Nat) (endpoint : Bool) (i : Nat) : α :=
  if endpoint ∧ 1 < num ∧ i + 1 = num then stop
  else
    let div := if endpoint then num - 1 else num
    let delta := stop - start
    if 0 < div then
      let step := delta / castIdx div
      if step == 0 then castIdx i / castIdx div * delta + start
      else castIdx i * step + start
    else castIdx i * delta + start

/-! ### `meshgrid` -/

/-- The indexing of `meshgrid`: Cartesian (`xy`, the default, in which the first two axes are
swapped) or matrix (`ij`). -/
inductive MeshIndexing where
  | xy
  | ij
deriving DecidableEq, Repr, Inhabited

/-- The shape of the arrays of `meshgrid` for inputs with `ns` entries: `ns`, with the first two
lengths swapped for the indexing `xy`. -/
@[expose] def meshShape (ix : MeshIndexing) (ns : List Nat) : Shape :=
  match ix, ns with
  | .xy, a :: b :: rest => b :: a :: rest
  | _, ns => ns

/-- The axis along which the array `k` of `meshgrid` of `n` inputs varies: `k`, except that the
indexing `xy` swaps the first two axes when there are at least two inputs. -/
@[expose] def meshAxis (ix : MeshIndexing) (n k : Nat) : Nat :=
  match ix with
  | .xy => if 2 ≤ n then (if k = 0 then 1 else if k = 1 then 0 else k) else k
  | .ij => k

theorem length_meshShape (ix : MeshIndexing) (ns : List Nat) :
    (meshShape ix ns).length = ns.length := by
  unfold meshShape
  split <;> simp

theorem meshAxis_lt {ix : MeshIndexing} {ns : List Nat} {k : Nat} (hk : k < ns.length) :
    meshAxis ix ns.length k < (meshShape ix ns).length := by
  rw [length_meshShape]
  unfold meshAxis
  split
  · split
    · split
      · lia
      · split <;> lia
    · exact hk
  · exact hk

theorem getElem_meshShape_meshAxis {ix : MeshIndexing} {ns : List Nat} {k : Nat}
    (hk : k < ns.length) : (meshShape ix ns)[meshAxis ix ns.length k]'(meshAxis_lt hk) = ns[k] := by
  cases ix with
  | ij => simp [meshShape, meshAxis]
  | xy =>
    match ns, k, hk with
    | [a], 0, _ => simp [meshShape, meshAxis]
    | a :: b :: rest, 0, _ => simp [meshShape, meshAxis]
    | a :: b :: rest, 1, _ => simp [meshShape, meshAxis]
    | a :: b :: rest, k + 2, hk => simp [meshShape, meshAxis]

/-- The number of entries of `t` is the product of the lengths of its axes up to `ax` and of the
lengths of the axes after `ax`. -/
theorem size_take_succ {t : Shape} {ax : Nat} (hax : ax < t.length) :
    size (t.take (ax + 1)) = size (t.take ax) * t[ax] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hax, Option.toList_some, size_append]
  simp

theorem size_take_mul_size_drop (t : Shape) (ax : Nat) :
    size (t.take ax) * size (t.drop ax) = size t := by
  rw [← size_append, List.take_append_drop]

/-! ### `tril` and `triu` -/

theorem ne_nil_of_two_le_length {s : Shape} (h : 2 ≤ s.length) : s ≠ [] := by
  rintro rfl; simp at h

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

variable {α : Type u} {β : Type v} [Storage α] [Storage β]

/-! ### Arrays of a given shape -/

/-- The array of shape `s` all of whose entries are `0`. NumPy's `empty` leaves the entries
unspecified, as uninitialized memory; Lean has none, and this function fills them with zeros. -/
@[expose] def empty [Zero α] (s : Shape) : NDArray α := full s 0

/-- The array of the shape of `a` all of whose entries are `0`. NumPy's `empty_like` leaves the
entries unspecified, as uninitialized memory; Lean has none, and this function fills them with
zeros. -/
@[expose] def emptyLike [Zero α] (a : NDArray α) : NDArray α := full a.shape 0

/-- The array of the shape of `a` all of whose entries are `x`, as NumPy's `full_like`. Its type of
entries is that of `x`, which plays the role of NumPy's `dtype` argument. -/
@[expose] def fullLike (a : NDArray α) (x : β) : NDArray β := full a.shape x

/-- The array of the shape of `a` all of whose entries are `0`, as NumPy's `zeros_like`. -/
@[expose] def zerosLike [Zero α] (a : NDArray α) : NDArray α := full a.shape 0

/-- The array of the shape of `a` all of whose entries are `1`, as NumPy's `ones_like`. -/
@[expose] def onesLike [One α] (a : NDArray α) : NDArray α := full a.shape 1

/-! ### `arange` -/

/-- The 1-dimensional array of length `n` whose entry `i` is `arangeValue idx x0 x1 i`: `x0`, `x1`,
then `x0 + idx i * (x1 - x0)` at position `i ≥ 2`. This is NumPy's `fill` loop of `arange`.

This is the specification; the code is `arangeFillImpl` (`arangeFill_eq_arangeFillImpl`). -/
@[expose] noncomputable def arangeFill {α : Type u} [Storage α] [Add α] [Sub α] [Mul α]
    (idx : Nat → α) (n : Nat) (x0 x1 : α) : NDArray α :=
  ofFn [n] fun j _ => arangeValue idx x0 x1 (j.headD 0)

/-- `arangeFill` as a buffer loop, which computes `x1 - x0` once, as NumPy does. -/
@[specialize] def arangeFillImpl {α : Type u} [Storage α] [Add α] [Sub α] [Mul α] (idx : Nat → α)
    (n : Nat) (x0 x1 : α) : NDArray α where
  shape := [n]
  buf :=
    let d := x1 - x0
    Storage.ofFn n fun i => if i.1 = 0 then x0 else if i.1 = 1 then x1 else x0 + idx i.1 * d
  size_buf := by simp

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

/-- The code of `arangeFill` computes `arangeFill`. -/
@[csimp] theorem arangeFill_eq_arangeFillImpl : @arangeFill = @arangeFillImpl := by
  funext α _ _ _ _ idx n x0 x1
  apply NDArray.ext (by rfl)
  intro j _ hj
  rw [getElem_arangeFillImpl]
  simp only [arangeFill, getElem_ofFn]

/-- NumPy's `arange(start, stop, step)` for integer arguments, with entries of type `α` (NumPy's
`dtype`; NumPy's default is `int64`). The length is `arangeLengthInt?`; the entries are `start`,
`start + step`, then `start + i * ((start + step) - start)`, computed in `α` after converting
`start` and `start + step` (`arangeFill`). Returns `none` where NumPy raises: for `step = 0`, and
for arguments outside the range of `int64`, for which NumPy uses another data type.

NumPy converts `start` and `start + step` to `float32` through `float64`, which rounds twice; this
function rounds once (`Int64.toFloat32`). The results differ only for some integers beyond `2 ^ 53`.
NumPy also rejects a `start` or `start + step` out of the range of a smaller integer type, where this
function wraps around. -/
@[expose, specialize] def arange? {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    (start stop : Int) (step : Int := 1) : Option (NDArray α) :=
  (arangeLengthInt? start stop step).map fun n =>
    arangeFill castIdx n (CastTarget.ofInt64 (Int64.ofInt start))
      (CastTarget.ofInt64 (Int64.ofInt (start + step)))

/-- NumPy's `arange(start, stop, step)` for integer arguments (`arange?`). Panics where NumPy
raises. -/
@[expose, specialize] def arange! {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    (start stop : Int) (step : Int := 1) : NDArray α :=
  getOrPanic (arange? start stop step) "arange: zero step, or arguments out of range"

/-- NumPy's `arange(start, stop, step)` for floating-point arguments, with entries of type `α`
(NumPy's `dtype`; NumPy's default is `float64`). The length is `arangeLengthFloat?`; the entries
are `start`, `start + step` (computed in `float64`), then `start + i * ((start + step) - start)`,
computed in `α` after converting `start` and `start + step` (`arangeFill`). Returns `none` where
NumPy raises: for `step = 0`, for a NaN or an infinite length.

Integer arguments mixed with floating-point ones are converted to floats first, as Python does in
`stop - start`. NumPy computes `start + step` exactly when both are integers: the results differ
only for integers beyond `2 ^ 53`. -/
@[expose, specialize] def arangeFloat? {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    (start stop : Float) (step : Float := 1) : Option (NDArray α) :=
  (arangeLengthFloat? start stop step).map fun n =>
    arangeFill castIdx n (CastTarget.ofFloat start) (CastTarget.ofFloat (start + step))

/-- NumPy's `arange(start, stop, step)` for floating-point arguments (`arangeFloat?`). Panics where
NumPy raises. -/
@[expose, specialize] def arangeFloat! {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    (start stop : Float) (step : Float := 1) : NDArray α :=
  getOrPanic (arangeFloat? start stop step) "arange: zero step, or invalid length"

/-! ### `linspace` -/

/-- The 1-dimensional array of length `num` whose entry `i` is `f i + start`, except the entry at
`last`, which is `stop`: the kernel of `linspaceImpl`. -/
@[specialize] def linspaceBuild {α : Type} [Storage α] [Add α] (start stop : α) (num last : Nat)
    (f : Nat → α) : NDArray α where
  shape := [num]
  buf := Storage.ofFn num fun i => if i.1 = last then stop else f i.1 + start
  size_buf := by simp

/-- `num` evenly spaced numbers from `start` to `stop` (included when `endpoint` holds), computed
as NumPy's `linspace` does: the entry `i` is `linspaceAt start stop num endpoint i`. The entries
are computed in `α`: in NumPy, `α` is the data type of `start` and `stop` (`float64` for Python
numbers), and the `dtype` argument only converts the result.

This is the specification; the code is `linspaceImpl` (`linspace_eq_linspaceImpl`). -/
@[expose] noncomputable def linspace {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    [Div α] [BEq α] [Zero α] (start stop : α) (num : Nat) (endpoint : Bool := true) : NDArray α :=
  ofFn [num] fun j _ => linspaceAt start stop num endpoint (j.headD 0)

/-- `linspace` with the step computed once, and the case of a zero step decided once, as NumPy
does. -/
@[specialize] def linspaceImpl {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    [Div α] [BEq α] [Zero α] (start stop : α) (num : Nat) (endpoint : Bool := true) : NDArray α :=
  let div := if endpoint then num - 1 else num
  let delta := stop - start
  let last := if endpoint && 1 < num then num - 1 else num
  if 0 < div then
    let divα : α := castIdx div
    let step := delta / divα
    if step == 0 then linspaceBuild start stop num last fun i => castIdx i / divα * delta
    else linspaceBuild start stop num last fun i => castIdx i * step
  else linspaceBuild start stop num last fun i => castIdx i * delta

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

/-- The code of `linspace` computes `linspace`. -/
@[csimp] theorem linspace_eq_linspaceImpl : @linspace = @linspaceImpl := by
  funext α _ _ _ _ _ _ _ _ start stop num endpoint
  apply NDArray.ext (by rw [shape_linspaceImpl]; rfl)
  intro j _ hj
  rw [getElem_linspaceImpl]
  simp only [linspace, getElem_ofFn]

/-! ### `logspace`, `geomspace` and `identity` -/

/-- NumPy's `logspace(start, stop, num, endpoint, base)`: `base` to the powers `linspace start stop`,
with C's `pow` (as NumPy's `power` on `float64`). -/
@[expose] def logspace (start stop : Float) (num : Nat) (endpoint : Bool := true)
    (base : Float := 10) : NDArray Float :=
  (linspace start stop num endpoint).map (Float.pow base)

@[simp] theorem shape_logspace (start stop : Float) (num : Nat) (endpoint : Bool) (base : Float) :
    (logspace start stop num endpoint base).shape = [num] := by
  rfl

/-- The entry `i` of `logspace start stop num endpoint base` is `base` to the power of the entry
`i` of `linspace` (`linspaceAt`), with C's `pow`. -/
theorem getElem_logspace (start stop : Float) (num : Nat) (endpoint : Bool) (base : Float)
    (j : List Nat) (hj : InBounds j (logspace start stop num endpoint base).shape) :
    (logspace start stop num endpoint base)[j] =
      Float.pow base (linspaceAt start stop num endpoint (j.headD 0)) := by
  unfold logspace
  exact (getElem_map _ _ _ _).trans (congrArg _ (by simp only [linspace, getElem_ofFn]))

/-- The entry `i` of `geomspace? start stop num endpoint`, as NumPy computes it: with `s` the sign
of `start`, the entry is `x * s` where `x` is `stop / s` at the last position when `endpoint` holds
(and `num > 1`), `start / s` at the position `0`, and otherwise `10` to the power of the entry `i` of
`linspace (log10 (start / s)) (log10 (stop / s)) num endpoint`. -/
@[expose] def geomspaceAt (start stop : Float) (num : Nat) (endpoint : Bool) (i : Nat) : Float :=
  let s := Scalar.sign start
  (if endpoint = true ∧ 1 < num ∧ i = num - 1 then stop / s
    else if i = 0 then start / s
    else Float.pow 10 (linspaceAt (Float.log10 (start / s)) (Float.log10 (stop / s)) num endpoint i)) * s

/-- NumPy's `geomspace(start, stop, num, endpoint)` on `float64`: with `s` the sign of `start`, the
entries `10 ^ y` for `y` in `linspace (log10 (start / s)) (log10 (stop / s))`, whose first (and last,
with `endpoint`) entries are set to `start / s` (and `stop / s`), all multiplied by `s`
(`geomspaceAt`). `none` if `start` or `stop` is zero, where NumPy raises.

This is the specification; the code is `geomspaceImpl?` (`geomspace?_eq_geomspaceImpl?`). -/
@[expose] noncomputable def geomspace? (start stop : Float) (num : Nat) (endpoint : Bool := true) :
    Option (NDArray Float) :=
  if start == 0 || stop == 0 then none
  else some (ofFn [num] fun j _ => geomspaceAt start stop num endpoint (j.headD 0))

/-- `geomspace?` computed as NumPy does: the entries of `logspace`, whose first and last entries are
then overwritten, multiplied by the sign of `start`. -/
def geomspaceImpl? (start stop : Float) (num : Nat) (endpoint : Bool := true) :
    Option (NDArray Float) :=
  if start == 0 || stop == 0 then none
  else
    let s := Scalar.sign start
    let a := start / s
    let b := stop / s
    let r := (logspace (Float.log10 a) (Float.log10 b) num endpoint).toArray
    let r := if 0 < num then r.set! 0 a else r
    let r := if 1 < num && endpoint then r.set! (num - 1) b else r
    some (ofArray [r.size] (r.map (· * s)) (by simp))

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

/-- The code of `geomspace?` computes `geomspace?`. -/
@[csimp] theorem geomspace?_eq_geomspaceImpl? : @geomspace? = @geomspaceImpl? := by
  funext start stop num endpoint
  unfold geomspace? geomspaceImpl?
  split
  · rfl
  · rename_i h
    simp only [Option.some.injEq]
    refine ((ofArray_geomspace (logspace (Float.log10 (start / Scalar.sign start))
      (Float.log10 (stop / Scalar.sign start)) num endpoint).toArray (n := num) (by simp) endpoint
      (start / Scalar.sign start) (stop / Scalar.sign start) (Scalar.sign start)
      (fun i => Float.pow 10 (linspaceAt (Float.log10 (start / Scalar.sign start))
        (Float.log10 (stop / Scalar.sign start)) num endpoint i)) (fun i hi => by
      rw [getElem_toArray, getElem_logspace]
      simp) _).trans ?_).symm
    rfl

/-- NumPy's `identity(n)`: the `n × n` identity matrix. -/
@[expose] def identity [Zero α] [One α] (n : Nat) : NDArray α := eye n n 0

/-! ### `meshgrid` -/

theorem pos_of_lt_size_take_succ {t : Shape} {ax : Nat} (hax : ax < t.length) {q : Nat}
    (hq : q < Shape.size (t.take (ax + 1))) : 0 < t[ax] := by
  rw [size_take_succ hax] at hq
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0, Nat.mul_zero] at hq
  exact Nat.not_lt_zero _ hq

theorem spreadAlong_lt {t : Shape} {ax : Nat} (hax : ax < t.length) {j : List Nat}
    (hj : InBounds j t) : ax < j.length := by
  rw [hj.length_eq]; exact hax

theorem spreadAlong_entry_lt {x : NDArray α} {t : Shape} {ax : Nat} (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) {j : List Nat} (hj : InBounds j t) :
    j[ax]'(spreadAlong_lt hax hj) < x.toArray.size := by
  have := hj.getElem_lt ax (spreadAlong_lt hax hj)
  rw [size_toArray, ← hN]
  exact this

/-- The array of shape `t` whose entry at `j` is the entry of `x` at the row-major position
`j[ax]`, where `t[ax]` is the number of entries of `x`: `x` spread along the axis `ax`.

This is the specification; the code is `spreadAlongImpl` (`spreadAlong_eq_spreadAlongImpl`). -/
@[expose] noncomputable def spreadAlong (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) : NDArray α :=
  ofFn t fun j hj => x.toArray[j[ax]'(spreadAlong_lt hax hj)]'(spreadAlong_entry_lt hax hN hj)

/-- `spreadAlong`, built row by row. When `ax` is the last axis with more than one entry, each row of
the axes up to `ax` is a copy of `x`; otherwise the rows of the axes after `ax` are constant. -/
@[specialize] def spreadAlongImpl (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) : NDArray α :=
  let N := t[ax]
  let B := Shape.size (t.drop (ax + 1))
  if hB : B = 1 then
    { shape := t
      buf := Storage.ofFn2 (Shape.size (t.take ax)) N (fun _ _ => ())
        (fun _ l hl => Storage.get x.buf l (by rw [x.size_buf, ← hN]; exact hl))
      size_buf := by
        rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, ← Nat.mul_one (_ * N), ← hB,
          ← size_take_succ hax, size_take_mul_size_drop] }
  else
    { shape := t
      buf := Storage.ofFn2 (Shape.size (t.take (ax + 1))) B
        (fun q hq => Storage.get x.buf (q % N) (by
          rw [x.size_buf, ← hN]
          exact Nat.mod_lt _ (pos_of_lt_size_take_succ hax hq)))
        (fun v _ _ => v)
      size_buf := by
        rw [Storage.size_eq, Storage.toArray_ofFn2, Array.size_ofFn, size_take_mul_size_drop] }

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

/-- The code of `spreadAlong` computes `spreadAlong`. -/
@[csimp] theorem spreadAlong_eq_spreadAlongImpl : @spreadAlong = @spreadAlongImpl := by
  funext α _ x t ax hax hN
  apply NDArray.ext (by rw [shape_spreadAlongImpl]; rfl)
  intro j _ hj
  rw [getElem_spreadAlongImpl]
  simp only [spreadAlong, getElem_ofFn]

/-- NumPy's `meshgrid(*xs, indexing=ix)`: one array per input, all of shape
`meshShape ix (xs.map (·.shape.size))`, in which the input `k` is spread along the axis
`meshAxis ix xs.length k`. As in NumPy, an input with several axes is read as its flattened entries;
the array API asks for 1-dimensional inputs. -/
@[expose] def meshgrid (xs : List (NDArray α)) (ix : MeshIndexing := .xy) : List (NDArray α) :=
  List.ofFn fun k : Fin xs.length =>
    spreadAlong xs[k] (meshShape ix (xs.map (·.shape.size))) (meshAxis ix xs.length k)
      (by simpa using meshAxis_lt (ix := ix) (ns := xs.map (·.shape.size)) (by simp))
      (by
        have := getElem_meshShape_meshAxis (ix := ix) (ns := xs.map (·.shape.size))
          (k := k) (by simp)
        simpa using this)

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

/-- Keeps the entries of the matrices of `a` (its last two axes) on and below the `k`-th diagonal,
and replaces the others by `0`: the entry at `[..., i, l]` is kept when `l ≤ i + k`.

This is the specification; the code is `trilImpl` (`tril_eq_trilImpl`). -/
@[expose] noncomputable def tril [Zero α] (a : NDArray α) (k : Int) (_h : 2 ≤ a.ndim) : NDArray α :=
  ofFn a.shape fun j hj =>
    if ((j.getD (a.ndim - 1) 0 : Nat) : Int) ≤ (j.getD (a.ndim - 2) 0 : Nat) + k then a[j] else 0

/-- `tril` as a rewrite of the buffer of `a`, row by row, in place when it is not shared. -/
@[specialize] def trilImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) : NDArray α :=
  have hr : a.shape ≠ [] := ne_nil_of_two_le_length h
  let N := a.shape.getD (a.ndim - 2) 0
  { shape := a.shape
    buf := Storage.mapRowsSame (Shape.size a.shape.dropLast) (a.shape.getLast hr)
      (fun q _ => (((q % N : Nat) : Int) + k + 1).toNat)
      (fun th l _ x => if l < th then x else 0)
      a.buf (by rw [a.size_buf, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf] }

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

/-- The code of `tril` computes `tril`. -/
@[csimp] theorem tril_eq_trilImpl : @tril = @trilImpl := by
  funext α _ _ a k h
  apply NDArray.ext (by rfl)
  intro j _ hj
  rw [getElem_trilImpl]
  exact getElem_ofFn ..

/-- Keeps the entries of the matrices of `a` (its last two axes) on and above the `k`-th diagonal,
and replaces the others by `0`: the entry at `[..., i, l]` is kept when `i + k ≤ l`.

This is the specification; the code is `triuImpl` (`triu_eq_triuImpl`). -/
@[expose] noncomputable def triu [Zero α] (a : NDArray α) (k : Int) (_h : 2 ≤ a.ndim) : NDArray α :=
  ofFn a.shape fun j hj =>
    if ((j.getD (a.ndim - 2) 0 : Nat) : Int) + k ≤ (j.getD (a.ndim - 1) 0 : Nat) then a[j] else 0

/-- `triu` as a rewrite of the buffer of `a`, row by row, in place when it is not shared. -/
@[specialize] def triuImpl [Zero α] (a : NDArray α) (k : Int) (h : 2 ≤ a.ndim) : NDArray α :=
  have hr : a.shape ≠ [] := ne_nil_of_two_le_length h
  let N := a.shape.getD (a.ndim - 2) 0
  { shape := a.shape
    buf := Storage.mapRowsSame (Shape.size a.shape.dropLast) (a.shape.getLast hr)
      (fun q _ => (((q % N : Nat) : Int) + k).toNat)
      (fun th l _ x => if th ≤ l then x else 0)
      a.buf (by rw [a.size_buf, size_eq_size_dropLast_mul hr])
    size_buf := by rw [Storage.size_mapRowsSame, a.size_buf] }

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

/-- The code of `triu` computes `triu`. -/
@[csimp] theorem triu_eq_triuImpl : @triu = @triuImpl := by
  funext α _ _ a k h
  apply NDArray.ext (by rfl)
  intro j _ hj
  rw [getElem_triuImpl]
  exact getElem_ofFn ..

theorem broadcastsTo_square {s : Shape} (h : s.length = 1) :
    BroadcastsTo s [s.getD 0 0, s.getD 0 0] := by
  match s, h with
  | [n], _ => exact ⟨by simp, by simp⟩

/-- NumPy's `tril(a, k)`. For a 1-dimensional array of length `n`, NumPy applies the mask to `a`
broadcast to the shape `[n, n]`, as this function does; the array API asks for at least two axes.
Returns `none` for a 0-dimensional array, which NumPy rejects. -/
@[expose] def tril? [Zero α] (a : NDArray α) (k : Int := 0) : Option (NDArray α) :=
  if h : 2 ≤ a.ndim then some (a.tril k h)
  else if h1 : a.ndim = 1 then
    some ((a.broadcastTo [a.shape.getD 0 0, a.shape.getD 0 0] (broadcastsTo_square h1)).tril k
      (by simp [ndim]))
  else none

/-- NumPy's `tril(a, k)` (`tril?`). Panics for a 0-dimensional array, which NumPy rejects. -/
@[expose] def tril! [Zero α] (a : NDArray α) (k : Int := 0) : NDArray α :=
  getOrPanic (a.tril? k) "tril: the array has no axis"

/-- NumPy's `triu(a, k)`. For a 1-dimensional array of length `n`, NumPy applies the mask to `a`
broadcast to the shape `[n, n]`, as this function does; the array API asks for at least two axes.
Returns `none` for a 0-dimensional array, which NumPy rejects. -/
@[expose] def triu? [Zero α] (a : NDArray α) (k : Int := 0) : Option (NDArray α) :=
  if h : 2 ≤ a.ndim then some (a.triu k h)
  else if h1 : a.ndim = 1 then
    some ((a.broadcastTo [a.shape.getD 0 0, a.shape.getD 0 0] (broadcastsTo_square h1)).triu k
      (by simp [ndim]))
  else none

/-- NumPy's `triu(a, k)` (`triu?`). Panics for a 0-dimensional array, which NumPy rejects. -/
@[expose] def triu! [Zero α] (a : NDArray α) (k : Int := 0) : NDArray α :=
  getOrPanic (a.triu? k) "triu: the array has no axis"

end NDArray

end Numeric
