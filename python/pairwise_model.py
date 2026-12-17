"""A model of the order in which NumPy adds floating-point numbers in `np.add.reduce` (`np.sum`), and
in the functions built on it (`mean`, `var`, `std`, `nansum`, `nanmean`).

`test_pairwise_model.py` checks it bit for bit against NumPy. `PAIRWISE.md` states the algorithm.

The model reduces C-contiguous arrays, as the differential tests produce them. Every value is a NumPy
scalar of the accumulation type, so that each addition is rounded as in NumPy.
"""

import itertools

import numpy as np

# NumPy's `PW_BLOCKSIZE` (`numpy/_core/src/umath/loops_utils.h.src`) is `16 * lanes`.
BUFSIZE = 8192  # NumPy's default buffer size (`np.getbufsize()`), in entries.


def lanes_of(dtype):
    """The number of accumulators of NumPy's pairwise sum: 8 for real numbers, 4 for complex
    numbers (whose real and imaginary parts are summed by the same scheme, with 4 accumulators
    each)."""
    return 4 if np.dtype(dtype).kind == "c" else 8


def start_of(dtype):
    """The value from which NumPy's pairwise sum adds the entries of a short run: `-0.0`, so that
    the sum of `-0.0`s is `-0.0`."""
    t = np.dtype(dtype).type
    return t(complex(-0.0, -0.0)) if np.dtype(dtype).kind == "c" else t(-0.0)


def pairwise(xs, dtype):
    """NumPy's pairwise sum of the sequence `xs`, in the type `dtype`.

    With `w = lanes_of(dtype)` and `n = len(xs)`:
    * `n < w`: the left fold from `-0.0`;
    * `w <= n <= 16 * w`: `w` accumulators, the accumulator `j` being the left fold of the entries
      `j, j + w, j + 2w, ...` below `n - n % w`, from entry `j`; then the accumulators are added
      pairwise, `((r0 + r1) + (r2 + r3)) + ((r4 + r5) + (r6 + r7))` (`(r0 + r1) + (r2 + r3)` for
      `w = 4`), and the last `n % w` entries are added to the result in order;
    * `n > 16 * w`: the sum of the pairwise sums of the first `k` entries and of the others, where
      `k = w * (n // (2 * w))`, half of `n` rounded down to a multiple of `w`.
    """
    t = np.dtype(dtype).type
    w = lanes_of(dtype)
    n = len(xs)
    if n < w:
        res = start_of(dtype)
        for x in xs:
            res = t(res + x)
        return res
    if n <= 16 * w:
        r = [t(xs[j]) for j in range(w)]
        m = n - n % w
        for i in range(w, m, w):
            for j in range(w):
                r[j] = t(r[j] + xs[i + j])
        while len(r) > 1:
            r = [t(r[2 * k] + r[2 * k + 1]) for k in range(len(r) // 2)]
        res = r[0]
        for i in range(m, n):
            res = t(res + xs[i])
        return res
    k = w * (n // (2 * w))
    return t(pairwise(xs[:k], dtype) + pairwise(xs[k:], dtype))


def normalize_axes(ndim, axis):
    if axis is None:
        return tuple(range(ndim))
    if not isinstance(axis, (tuple, list)):
        axis = (axis,)
    return tuple(a % ndim for a in axis)


def line_length(shape, mask):
    """The length of the runs that NumPy sums pairwise: the product of the lengths of the reduced
    axes after the last kept axis of length greater than 1. NumPy's iterator drops the axes of
    length 1 and merges the consecutive reduced axes; when the last remaining axis is kept, the
    inner loop is not a reduction and the length is 1."""
    length = 1
    for n, reduced in zip(reversed(shape), reversed(mask)):
        if reduced:
            length *= n
        elif n != 1:
            break
    return length


def fiber_sum(fiber, dtype, line, chunk=None):
    """The sum of a fiber (its entries in row-major order), as NumPy computes it: from `0`, add the
    pairwise sum of each run of `line` consecutive entries, or each entry if `line <= 1`. With
    `chunk` (a cast, which NumPy buffers), each run is cut into pieces of `chunk` entries, each
    summed pairwise."""
    t = np.dtype(dtype).type
    acc = t(0)
    if line <= 1:
        for x in fiber:
            acc = t(acc + x)
        return acc
    for s in range(0, len(fiber), line):
        run = fiber[s:s + line]
        step = chunk or line
        for c in range(0, len(run), step):
            acc = t(acc + pairwise(run[c:c + step], dtype))
    return acc


def add_reduce(a, axis=None, keepdims=False, dtype=None):
    """`np.add.reduce(a, axis, dtype, keepdims=keepdims)` on a C-contiguous array of floating-point
    or complex numbers. With a `dtype` other than that of `a`, the entries are cast and the runs are
    cut into pieces of `BUFSIZE` entries."""
    a = np.asarray(a)
    dt = np.dtype(dtype) if dtype is not None else a.dtype
    chunk = BUFSIZE if dt != a.dtype else None
    b = a.astype(dt)
    nd = b.ndim
    axes = normalize_axes(nd, axis)
    mask = [k in axes for k in range(nd)]
    kept = [k for k in range(nd) if not mask[k]]
    red = [k for k in range(nd) if mask[k]]
    line = line_length(b.shape, mask)
    kshape = [b.shape[k] for k in kept]
    nred = int(np.prod([b.shape[k] for k in red], dtype=np.int64))
    fibers = np.transpose(b, kept + red).reshape(kshape + [nred])
    out = np.empty(kshape, dtype=dt)
    for j in itertools.product(*[range(n) for n in kshape]):
        out[j] = fiber_sum(list(fibers[j]), dt, line, chunk)
    if keepdims:
        out = out.reshape([1 if mask[k] else b.shape[k] for k in range(nd)])
    return out if out.ndim else out[()]


def count(a, axis):
    n = 1
    for k in normalize_axes(a.ndim, axis):
        n *= a.shape[k]
    return n


def mean_dtype(a):
    return np.dtype(np.float64) if a.dtype.kind in "biu" else None


def mean(a, axis=None, keepdims=False):
    """`np.mean`: the sum (cast to `float64` for integers and booleans), divided by the count."""
    a = np.asarray(a)
    s = np.asarray(add_reduce(a, axis, keepdims, mean_dtype(a)))
    return (s / np.float64(count(a, axis))).astype(s.dtype)[()]


def var(a, axis=None, ddof=0, keepdims=False):
    """`np.var` of real numbers: the mean `m` as in `mean`, with `keepdims`; the squares of the
    deviations `(a - m) ** 2`, computed in the type of `m`; their sum, without a cast; divided by
    `max(n - ddof, 0)`."""
    a = np.asarray(a)
    dt = mean_dtype(a)
    s = np.asarray(add_reduce(a, axis, True, dt))
    m = (s / np.float64(count(a, axis))).astype(s.dtype)
    x = np.square(np.subtract(a, m))
    r = np.asarray(add_reduce(x, axis, keepdims))
    d = max(count(a, axis) - ddof, 0)
    return (r / np.float64(d)).astype(r.dtype)[()]


def std(a, axis=None, ddof=0, keepdims=False):
    v = np.asarray(var(a, axis, ddof, keepdims))
    return np.sqrt(v)[()]


def nansum(a, axis=None, keepdims=False):
    """`np.nansum` of floating-point numbers: the NaNs are replaced by `0`, then summed."""
    a = np.asarray(a)
    return add_reduce(np.where(np.isnan(a), a.dtype.type(0), a), axis, keepdims)


def nanmean(a, axis=None, keepdims=False):
    """`np.nanmean` of floating-point numbers: `nansum` divided by the number of non-NaN
    entries."""
    a = np.asarray(a)
    s = np.asarray(nansum(a, axis, keepdims))
    c = np.asarray(np.sum(~np.isnan(a), axis=axis, keepdims=keepdims, dtype=np.intp))
    with np.errstate(invalid="ignore", divide="ignore"):
        return np.true_divide(s, c).astype(s.dtype)[()]
