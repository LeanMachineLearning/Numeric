/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Creation.Defs
public import Numeric.NDArray.Creation.Impl
public import Numeric.Properties.NDArray.Creation.Impl
public import Numeric.NDArray.Join
public import Numeric.Properties.NDArray.Join
public import Numeric.Cast
public import Numeric.Scalar.Float
public import Numeric.Scalar.Ops
import all Numeric.NDArray.Creation.Impl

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
computes (`arangeValue`, `linspaceAt`, in `Numeric.NDArray.Creation.Defs`). Their code is a `*Impl`
twin in `Numeric.NDArray.Creation.Impl` (buffer loops, with the quantities shared by all entries
computed once), which a `@[csimp]` theorem substitutes in compiled code, from the theorems of
`Numeric.Properties.NDArray.Creation.Impl`. The other functions are compositions of
specifications, exposed so that the kernel evaluates them.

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

/-- `num` evenly spaced numbers from `start` to `stop` (included when `endpoint` holds), computed
as NumPy's `linspace` does: the entry `i` is `linspaceAt start stop num endpoint i`. The entries
are computed in `α`: in NumPy, `α` is the data type of `start` and `stop` (`float64` for Python
numbers), and the `dtype` argument only converts the result.

This is the specification; the code is `linspaceImpl` (`linspace_eq_linspaceImpl`). -/
@[expose] noncomputable def linspace {α : Type} [Storage α] [CastTarget α] [Add α] [Sub α] [Mul α]
    [Div α] [BEq α] [Zero α] (start stop : α) (num : Nat) (endpoint : Bool := true) : NDArray α :=
  ofFn [num] fun j _ => linspaceAt start stop num endpoint (j.headD 0)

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

/-- The code of `geomspace?` computes `geomspace?`. -/
@[csimp] theorem geomspace?_eq_geomspaceImpl? : @geomspace? = @geomspaceImpl? := by
  funext start stop num endpoint
  unfold geomspace? geomspaceImpl?
  split
  · rfl
  · rename_i h
    -- The code computes `logspace` from `linspaceImpl`.
    have e : ∀ x y, (linspaceImpl x y num endpoint).map (Float.pow 10) =
        logspace x y num endpoint := by
      intro x y
      rw [← linspace_eq_linspaceImpl]
      rfl
    simp only [Option.some.injEq, e]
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

/-- The array of shape `t` whose entry at `j` is the entry of `x` at the row-major position
`j[ax]`, where `t[ax]` is the number of entries of `x`: `x` spread along the axis `ax`.

This is the specification; the code is `spreadAlongImpl` (`spreadAlong_eq_spreadAlongImpl`). -/
@[expose] noncomputable def spreadAlong (x : NDArray α) (t : Shape) (ax : Nat) (hax : ax < t.length)
    (hN : t[ax] = x.shape.size) : NDArray α :=
  ofFn t fun j hj => x.toArray[j[ax]'(spreadAlong_lt hax hj)]'(spreadAlong_entry_lt hax hN hj)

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

/-- Keeps the entries of the matrices of `a` (its last two axes) on and below the `k`-th diagonal,
and replaces the others by `0`: the entry at `[..., i, l]` is kept when `l ≤ i + k`.

This is the specification; the code is `trilImpl` (`tril_eq_trilImpl`). -/
@[expose] noncomputable def tril [Zero α] (a : NDArray α) (k : Int) (_h : 2 ≤ a.ndim) : NDArray α :=
  ofFn a.shape fun j hj =>
    if ((j.getD (a.ndim - 1) 0 : Nat) : Int) ≤ (j.getD (a.ndim - 2) 0 : Nat) + k then a[j] else 0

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
