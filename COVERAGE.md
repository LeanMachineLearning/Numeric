# Coverage of NumPy

Numeric aims at feature parity with NumPy: first the core of array operations, defined as the
[Python array API standard](https://data-apis.org/array-api/2025.12/), then more of NumPy.

As of 2026-12-16, Numeric covers 119 of the standard's 135 main-namespace functions. 15 are
missing, and one (`from_dlpack`) does not apply to Lean. Several functions lack keyword arguments.
None of the standard's extensions (`linalg`, `fft`) is covered. Beyond the standard, the core array
functions of NumPy are partly covered (manipulation, statistics, comparison, products).

Each covered function has theorems for the shape and the entries of its result. Each is also tested
against NumPy 2.5.5 with `numeric-cli` and the hypothesis tests in `python/`, comparing floats bit
for bit.

Statuses:
* **done**: present and tested against NumPy.
* **partial**: present, with the gap stated.
* **missing**: absent.
* **n/a**: specific to Python and with no meaning for Lean values.

## Across all functions

| Topic | Status | Notes |
|---|---|---|
| Dtypes | done | bool, int8–int64, uint8–uint64, float32, float64, complex64, complex128 (`DType`, `AnyNDArray`). |
| Dtypes in the tests | partial | Most functions are tested on float64 and int64 only. The other dtypes are tested through `astype`, promotion and arithmetic. |
| Type promotion | partial | `result_type`, `can_cast` and the standard's table are done. Mixed dtypes are promoted only for `+ - * /` on `AnyNDArray`, not in the other binary functions. |
| Complex dtypes | partial | Arithmetic, negation, `==`, `abs` and `conj` exist on complex scalars. The other elementwise functions (`exp`, `log`, `sqrt`, trigonometric and hyperbolic functions, `sign`, `isnan`, …) are missing for complex arrays. |
| Narrow integer reductions | partial | `sum`, `prod`, `cumulative_sum` and `cumulative_prod` accumulate in the input type. NumPy accumulates int8–int32 in int64 and uint8–uint32 in uint64 by default (the `dtype` keyword). |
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
| `__getitem__`, integer arrays | `take`, index by one array | partial | One integer array. NumPy also takes several, mixed with slices. |
| `__setitem__` | | missing | Arrays are values: this needs a function returning the updated array, written in place when the buffer is not shared. Basic indices and boolean masks, with a value broadcast to the selection. |
| In-place operators (`+=`, …), `out=` | | n/a | Arrays are values: an update never changes another array. |
| `__bool__`, `__int__`, `__float__`, `__index__`, `__complex__` | `item` | done | |
| `device`, `to_device`, `__dlpack__`, `__array_namespace__` | | n/a | |

## Main namespace of the standard

### Creation

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `arange` | | missing | |
| `asarray` | `ofArray`, `ofList1`, literal syntax | done | |
| `empty`, `empty_like` | | missing | Lean has no uninitialized memory: these can return zeros, as NumPy may. |
| `eye` | `eye` | done | |
| `from_dlpack` | | n/a | |
| `full`, `ones`, `zeros` | `full`, `ones`, `zeros` | done | |
| `full_like`, `ones_like`, `zeros_like` | | missing | |
| `linspace` | | missing | |
| `meshgrid` | | missing | |
| `tril`, `triu` | | missing | |

### Data types

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `astype`, `can_cast`, `finfo`, `iinfo`, `result_type` | `astype`, `canCast`, `finfo`, `iinfo`, `resultType` | done | |
| `isdtype` | | missing | |

### Elementwise

| Function | Status | Notes |
|---|---|---|
| The 65 unary, binary and special functions of the standard other than `real` and `imag` (`abs` … `trunc`, `add` … `subtract`, `clip`) | done | For complex dtypes, see the first table. |
| `real`, `imag` | missing | Only as maps of the scalar functions (`x.map (·.re)`). |

### Indexing, linear algebra, manipulation

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `take`, `take_along_axis` | `take?`, `takeAlongAxis` | done | |
| `matmul`, `matrix_transpose`, `vecdot` | `matmul`, `matrixTranspose`, `vecdot` | done | |
| `tensordot` | `tensordot` | partial | `axes` as an integer only, not as a pair of axis lists. |
| `broadcast_to`, `broadcast_shapes` | `broadcastTo?`, `broadcastShapes` | done | |
| `broadcast_arrays` | | missing | |
| `concat`, `stack`, `unstack`, `expand_dims`, `squeeze`, `flip`, `roll`, `moveaxis`, `permute_dims`, `repeat`, `reshape`, `tile` | same names in camelCase | done | |

### Searching, sets, sorting, statistics, utilities

| Function | Numeric | Status | Notes |
|---|---|---|---|
| `argmax`, `argmin`, `count_nonzero`, `nonzero`, `where` | same names | done | |
| `searchsorted` | `searchsorted` | partial | No `sorter` argument. |
| `isin`, `unique_all`, `unique_counts`, `unique_inverse`, `unique_values` | same names | done | |
| `sort`, `argsort` | `sort`, `argsort` | done | Stable; NaNs last. |
| `max`, `min`, `mean`, `std`, `var` | same names | done | |
| `sum`, `prod`, `cumulative_sum`, `cumulative_prod` | same names | partial | No `dtype` argument, and no upcasting of narrow integers (first table). |
| `all`, `any` | `all`, `any` | done | |
| `diff` | | missing | |
| Constants `inf`, `nan`, `newaxis` | `Float.inf`, `Float.nan` (core), `newaxis` in indexing | done | |
| Constants `e`, `pi` | | missing | |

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
| Linear algebra | partial | Done: `dot`, `inner`, `vdot`, `outer`, `kron`, `trace`, `diagonal`. Missing: `einsum`, `numpy.linalg` (the extension above) |
| Statistics | partial | Done: `median`, `percentile`, `quantile` (method `linear`, scalar `q`), `ptp`, `bincount`, `digitize`, `nansum`, `nanprod`, `nancumsum`, `nancumprod`, `nanmax`, `nanmin`, `nanargmax`, `nanargmin`, `nanmedian`, `nanquantile`, `nanpercentile`, `histogram` (number of bins, `range`, `weights`; `float64` and integer entries). Missing: `average`, `cov`, `corrcoef`, `histogram` with bin edges, estimators or `density`, `nanmean`, `nanvar`, `nanstd`, the other quantile methods, array `q` |
| Sorting and searching | partial | `lexsort` (1-dimensional keys) done. Missing: `partition`, `argpartition` |
| Comparison | done | `isclose`, `allclose`, `array_equal` (with `equal_nan`), `array_equiv` |
| Random | missing | `numpy.random`, planned on PCG64 and Variates |
| FFT | missing | `numpy.fft` |
| Input and output | partial | `.npy` done. Missing: `.npz`, `loadtxt`, `savetxt`, `genfromtxt` |
| Dtypes | missing | float16, strings, datetimes, structured dtypes, masked arrays (`numpy.ma`) |

## Next

1. **The rest of the standard's main namespace and the array object:**
   * `__setitem__`;
   * the creation functions;
   * `diff`, `broadcast_arrays`, `isdtype`, `real`, `imag`, the constants `e` and `pi`;
   * complex elementwise functions;
   * promotion in every binary function;
   * the `dtype` argument and NumPy's upcasting of narrow integers;
   * `tensordot` with axis lists, and `searchsorted` with `sorter`;
   * tests of every function on every dtype.
2. **The core of NumPy beyond the standard:** indexing with several integer arrays, the
   `split`/`stack` family, `pad`, `diag`/`trace`/`outer`/`einsum`, `round` with `decimals`, and the
   statistics functions.
3. **Later:** the `linalg` and `fft` extensions, random arrays, other file formats, other dtypes.
