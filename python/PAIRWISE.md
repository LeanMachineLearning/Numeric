# The order of NumPy's floating-point sums

NumPy 2.5.5 on x86-64, checked bit for bit by `test_pairwise_model.py` against the model
`pairwise_model.py`. Sources: `numpy/_core/src/umath/loops_utils.h.src` (`@TYPE@_pairwise_sum`),
`loops_arithm_fp.dispatch.c.src` (the reduction branch of `FLOAT_add`, `DOUBLE_add`, `CFLOAT_add`,
`CDOUBLE_add`), `numpy/_core/src/umath/reduction.c` and `ufunc_object.c` (`reduce_loop`),
`numpy/_core/_methods.py` (`_mean`, `_var`).

## The pairwise sum of a run

`pw(x[0:n])`, with `w = 8` accumulators for real numbers, and `w = 4` for complex numbers (the
complex routine sums the real and imaginary parts with the same scheme, on `2n` interleaved
parts, which amounts to 4 accumulators per part):

* `n < w`: `res = -0.0` (`-0.0 - 0.0i`), then `res += x[i]` for `i = 0, …, n - 1`.
* `w ≤ n ≤ 16w` (`PW_BLOCKSIZE = 128` parts): `r[j] = x[j]` for `j < w`; then, for
  `i = w, 2w, …` while `i < n - n % w`, `r[j] += x[i + j]`; then the accumulators are added in a
  balanced tree, `res = ((r0 + r1) + (r2 + r3)) + ((r4 + r5) + (r6 + r7))` (for `w = 4`:
  `(r0 + r1) + (r2 + r3)`); then `res += x[i]` for the last `n % w` entries, in order.
* `n > 16w`: `k = w * (n / (2w))` (half of `n`, rounded down to a multiple of `w`), and
  `pw(x) = pw(x[0:k]) + pw(x[k:n])`.

The accumulation type is the type of the result. (`float16` accumulates in `float32`; Numeric has
no `float16`.)

## The reduction

`np.add.reduce(a, axis)` (and so `np.sum`) starts every output entry from the identity `+0.0` (the
initial value is never the first entry for `add`), then the iterator calls the inner loop. When the
inner loop is a reduction (the output does not move along it), it does `out += pw(inner run)`;
otherwise it is an element-by-element loop, `out[j] = out[j] + a[…]`.

Which loop is inner: NumPy's iterator, on a C-contiguous array, iterates in row-major order, drops
the axes of length 1 and merges consecutive axes that are both reduced or both kept. So, for the
fiber of an output entry (its entries in row-major order of the reduced coordinates):

* Let `L` be the product of the lengths of the reduced axes after the last kept axis of length
  greater than 1 (all reduced axes if there is none; `L = 1` if the last axis of length greater
  than 1 is kept).
* If `L ≤ 1`: the entry is the left fold `((0 + x0) + x1) + …` of the fiber.
* Otherwise the fiber is cut into consecutive runs of `L` entries, contiguous in memory, and the
  entry is `((0 + pw(run0)) + pw(run1)) + …`.

Examples: `axis=None` on any array, `axis=-1`, and `axis=(1, 2)` of a 3-D array sum each fiber as
one run. `axis=0` of an `(m, n)` array with `n > 1` is the left fold. `axis=(0, 2)` of an
`(a, b, c)` array with `b > 1` sums the `a` runs of length `c`; with `b = 1` it is one run.

There is no chunking for a reduction without a cast: a run of 10⁵ entries is one pairwise sum.

## Casts

When the entries are cast (`sum(dtype=…)` with a data type other than that of the array, and the
`float64` sums of integers in `mean`, `var` and `std`), NumPy's iterator buffers them: each run is
cut into pieces of `8192` entries (`np.getbufsize()`), from its start, and the entry is
`((0 + pw(piece0)) + pw(piece1)) + …` over all the pieces of all the runs. A buffer never spans
two runs (checked on `(5, 3000)` along `axis=1`). Element-by-element loops (`L ≤ 1`) are still left
folds.

## Functions built on the sum

* `mean(a)`: `add.reduce(a, dtype=float64 for integers and booleans, else the type of a)`, then
  each entry is divided by the count (computed in `float64` and rounded back, which for `float32` is
  the same as the `float32` division).
* `var(a, ddof)`: the mean `m` as above, with `keepdims`; `x = (a - m)²` in the type of `m` (a new
  contiguous array, so its sum has no cast); `add.reduce(x)`, divided by `max(n - ddof, 0)`.
  `std` is its square root.
* `nansum(a)`: `add.reduce` of `a` with its NaNs replaced by `0`; `nanmean`: that sum divided by the
  number of non-NaN entries.

Since every entry starts from `+0.0`, the `-0.0` from which the short runs start does not show in
`np.sum`: a sum of `-0.0`s is `0.0`. It would with `initial=-0.0`, which Numeric does not take.

## In Numeric

`Numeric/Pairwise.lean` specifies this order: `pairwiseSum w start` (the pairwise sum of a run),
`PairwiseSumOps` (`start` and `w` for each type), `sumRuns L B` (the sum of a fiber, with
`B = bufferSize` for a cast and `B = L` otherwise), and `runLength` (`L`). `NDArray.sum`,
`sumMap` (`sumAs`, `AnyNDArray.sum?` with a `dtype`), `mean`, `var`, `std`, `nansum` and the trace
of matrices follow it; `nanmean` does not yet.

## Not pinned down

* Arrays that are not C-contiguous (the iterator then orders the axes by their strides): Numeric's
  arrays are always row-major. `np.trace` sums a strided view of the diagonals: when an axis of the
  array comes after `axis1` and `axis2`, its stride is smaller than that of the diagonal, and the
  iterator adds the diagonals one by one; Numeric sums them pairwise.
* `where=`, `out=` and `initial=`: Numeric does not take them.
* Other platforms: the order is fixed by the C code above, not by the SIMD width, so it should be
  the same, but only x86-64 was checked.
