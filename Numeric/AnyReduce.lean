/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.AnyArith
public import Numeric.Properties.AnyArith
public import Numeric.NDArray.Statistics
public import Numeric.Properties.NDArray.Statistics
public import Numeric.NDArray.Sum
public import Numeric.Properties.NDArray.Sum

/-!
# Sums and products with a data type

NumPy's `sum`, `prod`, `cumulative_sum` and `cumulative_prod` take a `dtype` argument: the data
type of the result, in which the entries are accumulated. NumPy casts each entry to it (as
`astype`), then adds (multiplies) it to the running value, in the order of the reductions without
`dtype` (`NDArray.prod`, `NDArray.cumulativeSum`, …). Its sums with a cast to another data type cut
the runs that `NDArray.sum` sums pairwise into pieces of `bufferSize` entries, the size of the
buffer in which NumPy casts them (`NDArray.sumMap`, `AnyNDArray.sumIn?`).

* On typed arrays, `NDArray.sumAs β`, `prodAs β`, `cumulativeSumAs β` and `cumulativeProdAs β`
  accumulate in the type `β`, casting with `AsType`: `a.sumAs β` is NumPy's sum with a cast, which
  is `(a.astype β).sum` when the runs have at most `bufferSize` entries (`sumAs_eq_sum_astype`),
  computed without building `a.astype β` (`NDArray.sumMap`). The functions without `As`
  (`NDArray.sum`, …) accumulate in the type of the entries.
* On arrays of any data type, `AnyNDArray.sum?`, `prod?`, `cumulativeSum?` and `cumulativeProd?`
  take NumPy's `dtype` argument. Without it, they accumulate in NumPy's default data type
  (`DType.sumType`): `int64` for `bool` and the signed integer types of at most 32 bits, `uint64`
  for the unsigned ones of at most 32 bits, and the data type of the array otherwise. With a
  `dtype`, booleans add with `or` and multiply with `and`, as `np.add` and `np.multiply` do on
  them. Integer arithmetic wraps around, as in NumPy.

The casts are those of `astype` (`DType.cast?`). NumPy casts the entries of a reduction with the
`unsafe` rule, so that it also casts complex numbers to real types, discarding the imaginary part
with a `ComplexWarning`; Numeric rejects these casts, as `AnyNDArray.astype?` does. The casts of
floating-point numbers out of the range of an integer type differ too (`Numeric.Cast`).

## Computation

`AnyNDArray.sumIn?`, `AnyNDArray.reduceCast?` and `AnyNDArray.cumulativeCast?` are the general
case, for any data type and any operation, and specify the functions on `AnyNDArray` (`sum?_eq`,
…). They call the
operations through closures. Without `dtype` (or with the default one), the functions dispatch on
the data type to the typed functions (`sumDefault?`, …), which the compiler specializes, so that
the default sums run at the speed of the typed sums.
-/

public section

namespace Numeric

/-! ### Typed arrays -/

namespace NDArray

variable {α : Type} [Storage α]

/-- NumPy's `sum(a, axis, dtype=β)` for a type `β` other than that of the entries: the sum of the
entries cast to `β`, along the axes `axis` (all of them if `none`), in NumPy's order with a cast
(`NDArray.sumMap`): the runs are summed pairwise in pieces of `bufferSize` entries. It is
`(a.astype β).sum` when the runs have at most `bufferSize` entries (`sumAs_eq_sum_astype`).
Panics if an axis is out of range or repeated. -/
@[expose, specialize] def sumAs (β : Type) [Storage β] [AsType α β] [Add β] [Zero β] [PairwiseSumOps β]
    (a : NDArray α) (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.sumMap AsType.cast axis keepdims

/-- `sumAs`, or `none` if an axis is out of range or repeated. -/
@[expose, specialize] def sumAs? (β : Type) [Storage β] [AsType α β] [Add β] [Zero β] [PairwiseSumOps β]
    (a : NDArray α) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    Option (NDArray β) :=
  a.sumMap? AsType.cast axis keepdims

/-- NumPy's `prod(a, axis, dtype=β)`: the product of the entries cast to `β`, along the axes `axis`
(all of them if `none`). Each fiber is multiplied in `β` from `1`, in row-major order, each entry
being cast before it is multiplied (`prodAs_eq_prod_astype`). Panics if an axis is out of range or
repeated. -/
@[expose, specialize] def prodAs (β : Type) [Storage β] [AsType α β] [Mul β] [One β] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : NDArray β :=
  a.prodMap AsType.cast axis keepdims

/-- `prodAs`, or `none` if an axis is out of range or repeated. -/
@[expose, specialize] def prodAs? (β : Type) [Storage β] [AsType α β] [Mul β] [One β] (a : NDArray α)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Option (NDArray β) :=
  a.prodMap? AsType.cast axis keepdims

/-- NumPy's `cumulative_sum(a, axis=k, dtype=β)`: the cumulative sum along the axis `k` of the
entries cast to `β`, that is, the cumulative sum of `a.astype β`. -/
@[expose, specialize] def cumulativeSumAs (β : Type) [Storage β] [AsType α β] [Add β] [Zero β]
    (a : NDArray α) (k : Nat) (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray β :=
  a.cumulativeSumMap AsType.cast k hk includeInitial

/-- `cumulativeSumAs` along the axis `axis`, given as in the array API, or `none` if the axis is
invalid. -/
@[expose, specialize] def cumulativeSumAs? (β : Type) [Storage β] [AsType α β] [Add β] [Zero β]
    (a : NDArray α) (axis : Option Int := none) (includeInitial : Bool := false) :
    Option (NDArray β) :=
  a.cumulativeSumMap? AsType.cast axis includeInitial

/-- NumPy's `cumulative_prod(a, axis=k, dtype=β)`: the cumulative product along the axis `k` of the
entries cast to `β`, that is, the cumulative product of `a.astype β`. -/
@[expose, specialize] def cumulativeProdAs (β : Type) [Storage β] [AsType α β] [Mul β] [One β]
    (a : NDArray α) (k : Nat) (hk : k < a.ndim) (includeInitial : Bool := false) : NDArray β :=
  a.cumulativeProdMap AsType.cast k hk includeInitial

/-- `cumulativeProdAs` along the axis `axis`, given as in the array API, or `none` if the axis is
invalid. -/
@[expose, specialize] def cumulativeProdAs? (β : Type) [Storage β] [AsType α β] [Mul β] [One β]
    (a : NDArray α) (axis : Option Int := none) (includeInitial : Bool := false) :
    Option (NDArray β) :=
  a.cumulativeProdMap? AsType.cast axis includeInitial

end NDArray

/-! ### Data types -/

namespace DType

/-- NumPy's default data type of the sums and products of arrays of data type `dt` (and of their
cumulative versions): `int64` for `bool` and the signed integer types of at most 32 bits, `uint64`
for the unsigned integer types of at most 32 bits, and `dt` itself otherwise. -/
@[expose] def sumType : DType → DType
  | .bool | .int8 | .int16 | .int32 | .int64 => .int64
  | .uint8 | .uint16 | .uint32 | .uint64 => .uint64
  | dt => dt

/-- NumPy's parameters of the pairwise sums of entries of data type `dt` (`PairwiseSumOps`). The sums
of booleans are disjunctions, whose order does not matter. -/
@[expose, instance_reducible] def pairwiseSumOps : (dt : DType) → PairwiseSumOps dt.type
  | .bool => ⟨false, 8, by decide⟩
  | .int8 => inferInstanceAs (PairwiseSumOps Int8)
  | .int16 => inferInstanceAs (PairwiseSumOps Int16)
  | .int32 => inferInstanceAs (PairwiseSumOps Int32)
  | .int64 => inferInstanceAs (PairwiseSumOps Int64)
  | .uint8 => inferInstanceAs (PairwiseSumOps UInt8)
  | .uint16 => inferInstanceAs (PairwiseSumOps UInt16)
  | .uint32 => inferInstanceAs (PairwiseSumOps UInt32)
  | .uint64 => inferInstanceAs (PairwiseSumOps UInt64)
  | .float32 => inferInstanceAs (PairwiseSumOps Float32)
  | .float64 => inferInstanceAs (PairwiseSumOps Float)
  | .complex64 => inferInstanceAs (PairwiseSumOps Complex64)
  | .complex128 => inferInstanceAs (PairwiseSumOps Complex128)

/-- The zero of the data type `dt`: `false` for booleans. -/
@[expose] def zero : (dt : DType) → dt.type
  | .bool => false
  | .int8 => (0 : Int8)
  | .int16 => (0 : Int16)
  | .int32 => (0 : Int32)
  | .int64 => (0 : Int64)
  | .uint8 => (0 : UInt8)
  | .uint16 => (0 : UInt16)
  | .uint32 => (0 : UInt32)
  | .uint64 => (0 : UInt64)
  | .float32 => (0 : Float32)
  | .float64 => (0 : Float)
  | .complex64 => (0 : Complex64)
  | .complex128 => (0 : Complex128)

/-- The one of the data type `dt`: `true` for booleans. -/
@[expose] def one : (dt : DType) → dt.type
  | .bool => true
  | .int8 => (1 : Int8)
  | .int16 => (1 : Int16)
  | .int32 => (1 : Int32)
  | .int64 => (1 : Int64)
  | .uint8 => (1 : UInt8)
  | .uint16 => (1 : UInt16)
  | .uint32 => (1 : UInt32)
  | .uint64 => (1 : UInt64)
  | .float32 => (1 : Float32)
  | .float64 => (1 : Float)
  | .complex64 => (1 : Complex64)
  | .complex128 => (1 : Complex128)

end DType

/-! ### Arrays of any data type -/

namespace AnyNDArray

/-- The array of data type `dt` of a successful typed operation, or the error `msg`. -/
@[inline] def okOr (dt : DType) (r : Option (NDArray dt.type)) (msg : String) :
    Except String AnyNDArray :=
  match r with
  | some r => .ok ⟨dt, r⟩
  | none => .error msg

/-- The error message of a cast that `astype` rejects. -/
def castError (src dst : DType) : String :=
  s!"cannot cast {src} to {dst}: complex numbers cast only to complex types and bool"

/-- The error message of invalid reduction axes. -/
def axesError (axis : Option (List Int)) (ndim : Nat) : String :=
  s!"invalid axes {axis} for an array with {ndim} axes"

/-- The error message of an invalid axis of a cumulative operation. -/
def axisError (axis : Option Int) (ndim : Nat) : String :=
  s!"invalid axis {axis} for a cumulative operation on an array with {ndim} axes"

/-- Casts the entries of `a` to the data type `dt` and reduces them along the axes `axis` (all of
them if `none`): each fiber is folded with `op` from `init`, in row-major order, each entry being
cast before it is combined (`reduceCast?_eq_ok`). Fails if the cast is not allowed
(`DType.cast?`) or an axis is out of range or repeated. -/
def reduceCast? (dt : DType) (op : dt.type → dt.type → dt.type) (init : dt.type) (a : AnyNDArray)
    (axis : Option (List Int) := none) (keepdims : Bool := false) : Except String AnyNDArray :=
  match DType.cast? a.dtype dt with
  | none => .error (castError a.dtype dt)
  | some c => okOr dt (a.arr.reduceAxesFoldMap? op init c axis keepdims) (axesError axis a.arr.ndim)

/-- NumPy's sum of the entries of `a` in the data type `dt`, along the axes `axis` (all of them if
`none`), with `dt.add` (`or` on booleans), in NumPy's order (`sumIn?_eq_ok`): when `dt` is the data
type of `a`, the entries are not cast and each fiber is summed as by `NDArray.sum`; otherwise NumPy
casts them through its buffer, and each fiber is summed as by `NDArray.sumMap` (pieces of
`bufferSize` entries). Fails if the cast is not allowed (`DType.cast?`) or an axis is out of range or
repeated. -/
def sumIn? (dt : DType) (a : AnyNDArray) (axis : Option (List Int) := none)
    (keepdims : Bool := false) : Except String AnyNDArray :=
  letI : Add dt.type := ⟨dt.add⟩
  letI : Zero dt.type := ⟨dt.zero⟩
  letI : PairwiseSumOps dt.type := dt.pairwiseSumOps
  if h : a.dtype = dt then
    okOr dt ((h ▸ a.arr : NDArray dt.type).sum? axis keepdims) (axesError axis a.arr.ndim)
  else
    match DType.cast? a.dtype dt with
    | none => .error (castError a.dtype dt)
    | some c => okOr dt (a.arr.sumMap? c axis keepdims) (axesError axis a.arr.ndim)

/-- Casts the entries of `a` to the data type `dt` and folds them cumulatively with `op` along the
axis `axis` (`NDArray.cumulative?`), from `init` with `includeInitial`
(`cumulativeCast?_eq_ok`). Fails if the cast is not allowed (`DType.cast?`) or the axis is
invalid. -/
def cumulativeCast? (dt : DType) (op : dt.type → dt.type → dt.type) (init : dt.type)
    (a : AnyNDArray) (axis : Option Int := none) (includeInitial : Bool := false) :
    Except String AnyNDArray :=
  match DType.cast? a.dtype dt with
  | none => .error (castError a.dtype dt)
  | some c =>
    okOr dt ((a.arr.map c).cumulative? op init axis includeInitial) (axisError axis a.arr.ndim)

-- The compiler specializes the sums for each of the 13 data types.
set_option maxHeartbeats 400000 in
/-- `sumIn? a.dtype.sumType`, dispatched on the data type to the typed `sum?` and `sumAs?`, which
the compiler specializes (`sumDefault?_eq`). -/
def sumDefault? (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    Except String AnyNDArray :=
  let msg := axesError axis a.arr.ndim
  match a with
  | ⟨.bool, x⟩ => okOr .int64 (x.sumAs? Int64 axis keepdims) msg
  | ⟨.int8, x⟩ => okOr .int64 (x.sumAs? Int64 axis keepdims) msg
  | ⟨.int16, x⟩ => okOr .int64 (x.sumAs? Int64 axis keepdims) msg
  | ⟨.int32, x⟩ => okOr .int64 (x.sumAs? Int64 axis keepdims) msg
  | ⟨.int64, x⟩ => okOr .int64 (x.sum? axis keepdims) msg
  | ⟨.uint8, x⟩ => okOr .uint64 (x.sumAs? UInt64 axis keepdims) msg
  | ⟨.uint16, x⟩ => okOr .uint64 (x.sumAs? UInt64 axis keepdims) msg
  | ⟨.uint32, x⟩ => okOr .uint64 (x.sumAs? UInt64 axis keepdims) msg
  | ⟨.uint64, x⟩ => okOr .uint64 (x.sum? axis keepdims) msg
  | ⟨.float32, x⟩ => okOr .float32 (x.sum? axis keepdims) msg
  | ⟨.float64, x⟩ => okOr .float64 (x.sum? axis keepdims) msg
  | ⟨.complex64, x⟩ => okOr .complex64 (x.sum? axis keepdims) msg
  | ⟨.complex128, x⟩ => okOr .complex128 (x.sum? axis keepdims) msg

/-- `reduceCast? a.dtype.sumType DType.mul DType.one`, dispatched on the data type to the typed
`prodAs?`, which the compiler specializes (`prodDefault?_eq`). -/
def prodDefault? (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false) :
    Except String AnyNDArray :=
  let msg := axesError axis a.arr.ndim
  match a with
  | ⟨.bool, x⟩ => okOr .int64 (x.prodAs? Int64 axis keepdims) msg
  | ⟨.int8, x⟩ => okOr .int64 (x.prodAs? Int64 axis keepdims) msg
  | ⟨.int16, x⟩ => okOr .int64 (x.prodAs? Int64 axis keepdims) msg
  | ⟨.int32, x⟩ => okOr .int64 (x.prodAs? Int64 axis keepdims) msg
  | ⟨.int64, x⟩ => okOr .int64 (x.prodAs? Int64 axis keepdims) msg
  | ⟨.uint8, x⟩ => okOr .uint64 (x.prodAs? UInt64 axis keepdims) msg
  | ⟨.uint16, x⟩ => okOr .uint64 (x.prodAs? UInt64 axis keepdims) msg
  | ⟨.uint32, x⟩ => okOr .uint64 (x.prodAs? UInt64 axis keepdims) msg
  | ⟨.uint64, x⟩ => okOr .uint64 (x.prodAs? UInt64 axis keepdims) msg
  | ⟨.float32, x⟩ => okOr .float32 (x.prodAs? Float32 axis keepdims) msg
  | ⟨.float64, x⟩ => okOr .float64 (x.prodAs? Float axis keepdims) msg
  | ⟨.complex64, x⟩ => okOr .complex64 (x.prodAs? Complex64 axis keepdims) msg
  | ⟨.complex128, x⟩ => okOr .complex128 (x.prodAs? Complex128 axis keepdims) msg

/-- `cumulativeCast? a.dtype.sumType DType.add DType.zero`, dispatched on the data type to the typed
`cumulativeSumAs?`, which the compiler specializes (`cumulativeSumDefault?_eq`). -/
def cumulativeSumDefault? (a : AnyNDArray) (axis : Option Int := none)
    (includeInitial : Bool := false) : Except String AnyNDArray :=
  let msg := axisError axis a.arr.ndim
  match a with
  | ⟨.bool, x⟩ => okOr .int64 (x.cumulativeSumAs? Int64 axis includeInitial) msg
  | ⟨.int8, x⟩ => okOr .int64 (x.cumulativeSumAs? Int64 axis includeInitial) msg
  | ⟨.int16, x⟩ => okOr .int64 (x.cumulativeSumAs? Int64 axis includeInitial) msg
  | ⟨.int32, x⟩ => okOr .int64 (x.cumulativeSumAs? Int64 axis includeInitial) msg
  | ⟨.int64, x⟩ => okOr .int64 (x.cumulativeSumAs? Int64 axis includeInitial) msg
  | ⟨.uint8, x⟩ => okOr .uint64 (x.cumulativeSumAs? UInt64 axis includeInitial) msg
  | ⟨.uint16, x⟩ => okOr .uint64 (x.cumulativeSumAs? UInt64 axis includeInitial) msg
  | ⟨.uint32, x⟩ => okOr .uint64 (x.cumulativeSumAs? UInt64 axis includeInitial) msg
  | ⟨.uint64, x⟩ => okOr .uint64 (x.cumulativeSumAs? UInt64 axis includeInitial) msg
  | ⟨.float32, x⟩ => okOr .float32 (x.cumulativeSumAs? Float32 axis includeInitial) msg
  | ⟨.float64, x⟩ => okOr .float64 (x.cumulativeSumAs? Float axis includeInitial) msg
  | ⟨.complex64, x⟩ => okOr .complex64 (x.cumulativeSumAs? Complex64 axis includeInitial) msg
  | ⟨.complex128, x⟩ => okOr .complex128 (x.cumulativeSumAs? Complex128 axis includeInitial) msg

/-- `cumulativeCast? a.dtype.sumType DType.mul DType.one`, dispatched on the data type to the typed
`cumulativeProdAs?`, which the compiler specializes (`cumulativeProdDefault?_eq`). -/
def cumulativeProdDefault? (a : AnyNDArray) (axis : Option Int := none)
    (includeInitial : Bool := false) : Except String AnyNDArray :=
  let msg := axisError axis a.arr.ndim
  match a with
  | ⟨.bool, x⟩ => okOr .int64 (x.cumulativeProdAs? Int64 axis includeInitial) msg
  | ⟨.int8, x⟩ => okOr .int64 (x.cumulativeProdAs? Int64 axis includeInitial) msg
  | ⟨.int16, x⟩ => okOr .int64 (x.cumulativeProdAs? Int64 axis includeInitial) msg
  | ⟨.int32, x⟩ => okOr .int64 (x.cumulativeProdAs? Int64 axis includeInitial) msg
  | ⟨.int64, x⟩ => okOr .int64 (x.cumulativeProdAs? Int64 axis includeInitial) msg
  | ⟨.uint8, x⟩ => okOr .uint64 (x.cumulativeProdAs? UInt64 axis includeInitial) msg
  | ⟨.uint16, x⟩ => okOr .uint64 (x.cumulativeProdAs? UInt64 axis includeInitial) msg
  | ⟨.uint32, x⟩ => okOr .uint64 (x.cumulativeProdAs? UInt64 axis includeInitial) msg
  | ⟨.uint64, x⟩ => okOr .uint64 (x.cumulativeProdAs? UInt64 axis includeInitial) msg
  | ⟨.float32, x⟩ => okOr .float32 (x.cumulativeProdAs? Float32 axis includeInitial) msg
  | ⟨.float64, x⟩ => okOr .float64 (x.cumulativeProdAs? Float axis includeInitial) msg
  | ⟨.complex64, x⟩ => okOr .complex64 (x.cumulativeProdAs? Complex64 axis includeInitial) msg
  | ⟨.complex128, x⟩ => okOr .complex128 (x.cumulativeProdAs? Complex128 axis includeInitial) msg

/-- NumPy's `sum(a, axis, keepdims, dtype)`: the sum of the entries along the axes `axis` (all of
them if `none`), accumulated in the data type `dtype`, by default `a.dtype.sumType` (`int64` or
`uint64` for booleans and narrow integers), in NumPy's order (`sum?_eq`, `sumIn?_eq_ok`): the runs
along the last reduced axes are summed pairwise, in pieces of `bufferSize` entries when the entries
are cast to another data type; booleans add with `or`. Fails if the cast is not allowed or an axis
is out of range or repeated. -/
def sum? (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false)
    (dtype : Option DType := none) : Except String AnyNDArray :=
  let dt := dtype.getD a.dtype.sumType
  if dt = a.dtype.sumType then a.sumDefault? axis keepdims
  else a.sumIn? dt axis keepdims

/-- NumPy's `prod(a, axis, keepdims, dtype)`: the product of the entries along the axes `axis` (all
of them if `none`), accumulated in the data type `dtype`, by default `a.dtype.sumType`. Each fiber
is multiplied from `1` in row-major order, each entry being cast before it is multiplied
(`prod?_eq`, `reduceCast?_eq_ok`); booleans multiply with `and`. Fails if the cast is not allowed or
an axis is out of range or repeated. -/
def prod? (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false)
    (dtype : Option DType := none) : Except String AnyNDArray :=
  let dt := dtype.getD a.dtype.sumType
  if dt = a.dtype.sumType then a.prodDefault? axis keepdims
  else a.reduceCast? dt dt.mul dt.one axis keepdims

/-- NumPy's `cumulative_sum(a, axis, dtype, include_initial)`: the cumulative sum along the axis
`axis`, accumulated in the data type `dtype`, by default `a.dtype.sumType` (`cumulativeSum?_eq`,
`cumulativeCast?_eq_ok`). Fails if the cast is not allowed or the axis is invalid. -/
def cumulativeSum? (a : AnyNDArray) (axis : Option Int := none) (includeInitial : Bool := false)
    (dtype : Option DType := none) : Except String AnyNDArray :=
  let dt := dtype.getD a.dtype.sumType
  if dt = a.dtype.sumType then a.cumulativeSumDefault? axis includeInitial
  else a.cumulativeCast? dt dt.add dt.zero axis includeInitial

/-- NumPy's `cumulative_prod(a, axis, dtype, include_initial)`: the cumulative product along the axis
`axis`, accumulated in the data type `dtype`, by default `a.dtype.sumType` (`cumulativeProd?_eq`,
`cumulativeCast?_eq_ok`). Fails if the cast is not allowed or the axis is invalid. -/
def cumulativeProd? (a : AnyNDArray) (axis : Option Int := none) (includeInitial : Bool := false)
    (dtype : Option DType := none) : Except String AnyNDArray :=
  let dt := dtype.getD a.dtype.sumType
  if dt = a.dtype.sumType then a.cumulativeProdDefault? axis includeInitial
  else a.cumulativeCast? dt dt.mul dt.one axis includeInitial

/-- NumPy's `sum`, as `sum?`. Panics if the cast is not allowed or an axis is invalid. -/
def sum! (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false)
    (dtype : Option DType := none) : AnyNDArray :=
  getOrPanic (a.sum? axis keepdims dtype)

/-- NumPy's `prod`, as `prod?`. Panics if the cast is not allowed or an axis is invalid. -/
def prod! (a : AnyNDArray) (axis : Option (List Int) := none) (keepdims : Bool := false)
    (dtype : Option DType := none) : AnyNDArray :=
  getOrPanic (a.prod? axis keepdims dtype)

/-- NumPy's `cumulative_sum`, as `cumulativeSum?`. Panics if the cast is not allowed or the axis is
invalid. -/
def cumulativeSum! (a : AnyNDArray) (axis : Option Int := none) (includeInitial : Bool := false)
    (dtype : Option DType := none) : AnyNDArray :=
  getOrPanic (a.cumulativeSum? axis includeInitial dtype)

/-- NumPy's `cumulative_prod`, as `cumulativeProd?`. Panics if the cast is not allowed or the axis
is invalid. -/
def cumulativeProd! (a : AnyNDArray) (axis : Option Int := none) (includeInitial : Bool := false)
    (dtype : Option DType := none) : AnyNDArray :=
  getOrPanic (a.cumulativeProd? axis includeInitial dtype)

end AnyNDArray

end Numeric
