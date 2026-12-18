# Coverage of NumPy

Numeric aims at feature parity with NumPy: first the core of array operations, defined as the
[Python array API standard](https://data-apis.org/array-api/2025.12/), then more of NumPy.

As of 2026-12-17, Numeric covers all of the standard's 135 main-namespace functions except
`from_dlpack`, which does not apply to Lean, with their keyword arguments, and assignment
(`__setitem__`). Beyond the standard, it covers much of NumPy's core array functions (manipulation,
statistics, comparison, products, indexing: see the last table). None of the standard's extensions
(`linalg`, `fft`) is covered.

Each covered function has theorems that say what it computes (see [Specifications](#specifications)),
and `lake test` checks that every array operation has at least one. Each is also tested against
NumPy 2.5.5 with `numeric-cli` and the hypothesis tests in `python/`, comparing floats bit for bit.

Statuses:
* **done**: present and tested against NumPy.
* **partial**: present, with the gap stated.
* **missing**: absent.
* **n/a**: specific to Python and with no meaning for Lean values.

## Across all functions

| Topic | Status | Notes |
|---|---|---|
| Dtypes | done | bool, int8–int64, uint8–uint64, float32, float64, complex64, complex128 (`DType`, `AnyNDArray`). |
| Dtypes in the tests | partial | The functions beyond the standard, the creation and assignment functions and the complex functions are tested on every dtype. Most other functions of the standard are tested on float64 and int64 only; the other dtypes are tested through `astype`, promotion and arithmetic. |
| Type promotion | done | `result_type`, `can_cast`, the standard's table, and NumPy's promotion in every binary function on `AnyNDArray` (`AnyNDArray.add?`, `floorDivide?`, `equal?`, …). Departure: NumPy computes float functions of bool, int8 and uint8 in float16, which Numeric does not have; it rejects them. |
| Complex dtypes | done | Every elementwise function of the standard, written in a clean room from the C standard's Annex G, published algorithms and NumPy's own code. Bit for bit with NumPy on every machine: `reciprocal`, `round`, `isnan`, `isinf`, `isfinite`, `maximum`, `minimum`, comparisons. NumPy computes the others with the C library, whose last bits depend on the machine and its version: against the C library of the machine where they were written, `sqrt`, `log1p`, and `exp`, `sin`, `cos`, `tan`, `sinh`, `cosh`, `tanh` on complex64 are bit for bit, the others within 4 ULP; the tests allow 8 ULP (for `power`, whose error grows with `|w log z|`, 8 + 4 `|w log z|`). Departures: Lean's floats have a single NaN without a sign, so a few results built from NaNs differ in the sign of a zero or an infinity (`Complex.pow`). |
| Narrow integer reductions | done | `AnyNDArray.sum?`, `prod?`, `cumulativeSum?` and `cumulativeProd?` accumulate as NumPy does by default (int8–int32 in int64, uint8–uint32 in uint64), or in the given `dtype`; `NDArray.sumAs` and the like in the typed API. `NDArray.sum` keeps the input type. |
| Storage | partial | float64 is unboxed (`FloatArray`). The other dtypes are boxed `Array`s, which is correct but slower and larger. |

## Array object

| Feature | Numeric | Status | Notes |
|---|---|---|---|
| `dtype`, `shape`, `ndim`, `size` | `HasDType`, `shape`, `ndim`, `size` | done | |
| `T`, `mT` | `transpose`, `matrixTranspose` | done | |
| Arithmetic, comparison and bitwise operators | `+ - * / % ^`, `-x`, named functions | done | The operators broadcast. Comparisons and bitwise operators are named functions (`less`, `bitwiseAnd`, …). |
| `@` | `matmul` | done | A named function: Lean's `*` is the elementwise product. |
| `__getitem__`, basic indexing | `index?`, `a⟦…⟧` | done | Integers, slices, `...`, `newaxis`. |
| `__getitem__`, boolean mask | `maskIndex` | done | |
| `__getitem__`, integer arrays | `indexArrays?` | done | Several integer and boolean arrays mixed with basic items, with NumPy's placement of the broadcast axes. Departure: 0-dimensional boolean indices are rejected. |
| `__setitem__` | `setIndex?`, `fillIndex?`, `setMask?`, `fillMask?`, `setIndexArray?`, `fillIndexArray?` | done | Functions returning the updated array, written in place when the buffer is not shared: basic indices, boolean masks, and integer arrays (the last write wins). Departure: for an index selecting one entry, NumPy's boolean arrays accept a value of one entry with axes (Python's `bool`); Numeric requires a 0-dimensional value, as NumPy does for the other dtypes. |
| In-place operators (`+=`, …), `out=` | | n/a | Arrays are values: an update never changes another array. |
| `__bool__`, `__int__`, `__float__`, `__index__`, `__complex__` | `item` | done | |
| `device`, `to_device`, `__dlpack__`, `__array_namespace__` | | n/a | |

## Main namespace of the standard

### Creation

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `arange` | `arange?`, `arangeFloat?` | done | NumPy's length and float values. |
| `asarray` | `ofArray`, `ofList1`, literal syntax | done | |
| `empty`, `empty_like` | `empty`, `emptyLike` | done | Filled with zeros: Lean has no uninitialized memory. |
| `eye` | `eye` | done | |
| `from_dlpack` | | n/a | |
| `full`, `ones`, `zeros` | `full`, `ones`, `zeros` | done | |
| `full_like`, `ones_like`, `zeros_like` | `fullLike`, `onesLike`, `zerosLike` | done | |
| `linspace` | `linspace` | done | NumPy's float computation. |
| `meshgrid` | `meshgrid` | done | `xy` and `ij`. |
| `tril`, `triu` | `tril?`, `triu?` | done | |

### Data types

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `astype`, `can_cast`, `finfo`, `iinfo`, `result_type` | `astype`, `canCast`, `finfo`, `iinfo`, `resultType` | done | |
| `isdtype` | `DType.isdtype` | done | |

### Elementwise

| Function | Status | Notes |
|---|---|---|
| The 67 unary, binary and special functions of the standard (`abs` … `trunc`, `add` … `subtract`, `clip`) | done | Bit for bit with NumPy on real dtypes for the exactly defined functions (arithmetic, comparisons, rounding, `sqrt`, …). The transcendental functions are within a few ULP: depending on the processor, NumPy computes them with the C library, as Numeric does (then they are bit for bit, except `expm1` and `log1p`, within 1 ULP), or with its own SIMD code. For complex dtypes, see the first table. |

### Indexing, linear algebra, manipulation

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `take`, `take_along_axis` | `take?`, `takeAlongAxis` | done | |
| `matmul`, `matrix_transpose`, `vecdot` | `matmul`, `matrixTranspose`, `vecdot` | done | `vecdot` conjugates the entries of its first argument, as the standard (`Conjugate`, the identity on real types). |
| `tensordot` | `tensordot`, `tensordotAxes?` | done | |
| `broadcast_to`, `broadcast_shapes` | `broadcastTo?`, `broadcastShapes` | done | |
| `broadcast_arrays` | `broadcastArrays?` | done | |
| `concat`, `stack`, `unstack`, `expand_dims`, `squeeze`, `flip`, `roll`, `moveaxis`, `permute_dims`, `repeat`, `reshape`, `tile` | same names in camelCase | done | |

### Searching, sets, sorting, statistics, utilities

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `argmax`, `argmin`, `count_nonzero`, `nonzero`, `where` | same names | done | |
| `searchsorted` | `searchsorted`, `searchsortedSorter?` | done | |
| `isin`, `unique_all`, `unique_counts`, `unique_inverse`, `unique_values` | same names | done | |
| `sort`, `argsort` | `sort`, `argsort` | done | Stable; NaNs last. |
| `max`, `min`, `mean`, `std`, `var` | same names | done | `mean`, `var` and `std` sum in NumPy's pairwise order: bit for bit on arbitrary floats. |
| `sum`, `prod`, `cumulative_sum`, `cumulative_prod` | same names, `AnyNDArray.sum?` … with `dtype` | done | See the first table. `sum` follows NumPy's pairwise order, with the pieces of NumPy's buffer when it casts (`dtype`): bit for bit on arbitrary floats (`python/PAIRWISE.md`). |
| `all`, `any` | `all`, `any` | done | |
| `diff` | `diff?` | done | |
| Constants `inf`, `nan`, `newaxis` | `Float.inf`, `Float.nan` (core), `newaxis` in indexing | done | |
| Constants `e`, `pi` | `Constants.e`, `Constants.pi` | done | |

### Extensions of the standard

| Extension | Status | Functions |
|---|---|---|
| `linalg` | missing, except `matmul`, `matrix_transpose`, `tensordot`, `vecdot` | `cholesky`, `cross`, `det`, `diagonal`, `eig`, `eigh`, `eigvals`, `eigvalsh`, `inv`, `matrix_norm`, `matrix_power`, `matrix_rank`, `outer`, `pinv`, `qr`, `slogdet`, `solve`, `svd`, `svdvals`, `trace`, `vector_norm` |
| `fft` | missing | `fft`, `ifft`, `fftn`, `ifftn`, `rfft`, `irfft`, `rfftn`, `irfftn`, `hfft`, `ihfft`, `fftfreq`, `rfftfreq`, `fftshift`, `ifftshift` |

## NumPy beyond the standard

Partly covered: each row names what is done and what is missing.

| Area | Status | Examples |
|---|---|---|
| Indexing | done | Several integer arrays and masks at once (`indexArrays?`), `argwhere`, `put` (modes raise, wrap, clip), `place`, `ix_` |
| Manipulation | partial | Done: `split`, `array_split`, `hsplit`, `vsplit`, `dsplit`, `vstack`, `hstack`, `dstack`, `column_stack`, `pad` (modes constant, edge, reflect, symmetric, wrap), `swapaxes`, `ravel`, `atleast_1d`, `atleast_2d`, `atleast_3d`, `insert`, `delete`, `append`, `resize`, `trim_zeros`. Missing: `pad` with other modes or per-axis constants |
| Creation | partial | Done: `logspace`, `geomspace`, `diag`, `identity`. Missing: `fromfunction`, `logspace`/`geomspace` with array arguments or `dtype` |
| Elementwise | partial | Missing: `round` with `decimals`, `cbrt`, `exp2`, `fmod`, `divmod`, `modf`, `gcd`, `lcm`, `ldexp`, `frexp`, `degrees`, `radians`, `sinc`, `heaviside` (some exist as scalar functions in `Numeric/Scalar/`) |
| Linear algebra | partial | Done: `dot`, `inner`, `vdot`, `outer`, `kron`, `trace`, `diagonal`. `vdot` conjugates its first argument, as NumPy. Missing: `einsum`, `numpy.linalg` (the extension above) |
| Statistics | partial | Done: `median`, `percentile`, `quantile` (method `linear`, scalar `q`), `ptp`, `bincount`, `digitize`, `nansum`, `nanprod`, `nancumsum`, `nancumprod`, `nanmax`, `nanmin`, `nanargmax`, `nanargmin`, `nanmean`, `nanmedian`, `nanquantile`, `nanpercentile`, `histogram` (number of bins, `range`, `weights`; `float64` and integer entries). Missing: `average`, `cov`, `corrcoef`, `histogram` with bin edges, estimators or `density`, `nanvar`, `nanstd`, the other quantile methods, array `q` |
| Sorting and searching | partial | `lexsort` (1-dimensional keys) done. Missing: `partition`, `argpartition` |
| Comparison | done | `isclose`, `allclose`, `array_equal` (with `equal_nan`), `array_equiv` |
| Random | missing | `numpy.random`, planned on PCG64 and Variates |
| FFT | missing | `numpy.fft` |
| Input and output | partial | `.npy` done. Missing: `.npz`, `loadtxt`, `savetxt`, `genfromtxt` |
| Dtypes | missing | float16, strings, datetimes, structured dtypes, masked arrays (`numpy.ma`) |

## Specifications

`NumericTests/SpecCoverage.lean`, run by `lake test`, sorts the 619 array operations of the code
modules by what their theorems say:

| Level | Operations | Meaning |
|---|---|---|
| Entries | 355 | A theorem gives the entries of the result (`getElem_*`), next to its shape and when it succeeds. |
| Reduced | 243 | A theorem equates the operation with an expression of specified operations: `?` versions and their kernels, `!` versions (`f! = r` when `f? = some r`), the `AnyNDArray` operations as their typed versions. |
| Other theorems | 15 | Internal helpers (`setFlat`, `scatterIndex`, `tdLeft`, `diffIterImpl`, …) and `AnyNDArray.flatten`, `replaceNaN`, specified through the operations that use them. |
| Exceptions | 6 | Reading `.npy` files (input and output, checked by every differential test), and three kernels specified through their only operation. The check fails on any other operation without a theorem. |

91 operations are specifications with a proved fast twin registered by `@[csimp]`: the
primitives (`ofFn`, `map`, `gather`, the zips, `reshape`), the gathers, reductions, scans, scatters,
sorts, set operations, searches and products. The other array operations are wrappers, or are listed
in `NumericTests/SpecReview/` as compositions of specifications (286) or as kernels used only inside
twins (44); `lake test` fails on an operation in none of these groups. The specifications are in
`Numeric/NDArray/<Area>.lean`, their fast code in `Numeric/NDArray/<Area>/Impl.lean` below them.
`PLAN-specs-as-definitions.md` describes the review.

Sums are specified in NumPy's order (`Numeric/Pairwise.lean`, `python/PAIRWISE.md`): the runs of
consecutive entries along the last reduced axes are summed pairwise (`pairwiseSum`, with NumPy's 8
accumulators, 4 for complex numbers, and its blocks of 128 entries) and added in order to `0`, in
pieces of 8192 entries when NumPy casts them. `NDArray.sum` is this specification, a definition the
kernel evaluates (`NumericTests/DecidePairwise.lean`); its code is a proved twin registered by
`@[csimp]` (`sum_eq_sumImpl`, in `Numeric/NDArray/Sum.lean`), with the accumulators in local
variables. For an associative and commutative addition, as on integers, the
sums are left folds (`sum_eq_reduceAxes_foldl`).

Beyond entries, the characteristic properties are proved: `sort` sorts each lane and `argsort` is
stable, `lexsort` sorts lexicographically and stably, `argmax` is the first maximum (the first NaN
if there is one), `nanmax` the maximum of the numbers, `unique` the entries without duplicates,
`searchsorted` the insertion point, `trim_zeros` the slice between the first and the last nonzero
entry. These hold for floats too: core v4.37.0 defines the comparisons of `Float` and `Float32`
through a logical model, from which `Numeric/Properties/FloatOrder.lean` proves that `≤` is transitive,
and total on the numbers that are not NaN.

Theorems hold for every element type and say nothing about the rounding of float arithmetic: where
the order of evaluation matters, they fix it. Known limits:

* `histogram`: each count is the number of entries whose computed bin is that bin. That a bin's
  entries lie between its edges, as NumPy's corrections ensure, holds when the float estimate of
  the bin is off by at most one (`histBin_eq_of_near`); proving that bound needs float error
  analysis.
* `geomspace`: the first and last entries are `start / s * s` and `stop / s * s` with `s` the sign
  of `start`, as NumPy computes them; that these equal `start` and `stop` is a fact of float
  arithmetic, not proved.
* `nanargmax` and `nanargmin` on `Float32`, and on fibers whose numbers are all `-inf`, are
  characterized through `argmax` of the array with the NaNs replaced, not directly.
* `indexArrays?` (several integer arrays in one index) is reduced to `takeAxes?` on its prepared
  items; `setMask?` and `setIndexArray?` have entry theorems in terms of an internal source map.

## Next

1. **The rest of NumPy's core array functions:** `einsum`, `partition` and `argpartition`, `average`,
   `cov`, `corrcoef`, `nanvar`, `nanstd`, the other `quantile` methods and array `q`, `histogram` with
   bin edges, the elementwise functions missing above, and tests of the standard's functions on every
   dtype.
2. **The rest of NumPy's summation order:** `nanmean` (still a left fold of the numbers), `trace` of
   arrays with axes after `axis1` and `axis2` (NumPy then adds the diagonals one by one), and
   `mean`/`var` of integer arrays with runs of more than 8192 entries (NumPy casts them through its
   buffer; Numeric converts them to `float64` first). `sum`, `mean`, `var`, `std`, `nansum` and the
   trace of matrices follow NumPy's order.
3. **Later:** the `linalg` and `fft` extensions, random arrays, other file formats, other dtypes.
