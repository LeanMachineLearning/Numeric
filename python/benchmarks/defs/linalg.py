"""Products of arrays and `trace`, after NumPy's `bench_linalg.py`: square matrices (`n` entries,
side `√n`), rectangular ones with a side of 16, stacks of 16 × 16 matrices, and vectors.

NumPy's BLAS sums the products in its own order and does not fix the sign of a zero sum, so the
results are compared up to rounding (`close`) and to the sign of zeros. `flops` counts a
multiplication and an addition per term of the sums (8 for complex numbers), or one multiplication
per entry of `outer` and `kron`.
"""

import numpy as np

from .. import data
from ..core import Case, benchmark

# Square matrices of 10 × 10 to 1000 × 1000, and the other shapes up to a million entries.
MSIZES = (10**2, 10**4, 10**6)
RSIZES = (10**3, 10**5, 10**6)


def product(inputs, numpy, flops, args=()):
    """The case of a product: compared up to rounding and to the sign of zeros."""
    return Case(inputs, list(args), numpy, flops=float(flops), signed_zeros=False)


def square_pair(n, dtype="float64"):
    r = data.side(n)
    return r, data.random((r, r), dtype, seed=0), data.random((r, r), dtype, seed=1)


@benchmark("matmul", complexity="n^1.5", sizes=MSIZES)
def matmul(n):
    r = data.side(n)
    a, b = data.random((r, r), seed=0), data.random((r, r), seed=1)
    return Case([a, b], [], lambda: a @ b, flops=2.0 * r**3, signed_zeros=False)


@benchmark("matmul", complexity="n^1.5", sizes=(10**2, 10**4, 10**5), name="matmul (int64)")
def matmul_int(n):
    # No BLAS for integers: NumPy runs its own loops.
    r, a, b = square_pair(n, "int64")
    return product([a, b], lambda: a @ b, 2 * r**3)


@benchmark("matmul", complexity="n", sizes=RSIZES, name="matmul (shapes)",
           shape=("tall", "wide", "matvec", "stacked"))
def matmul_shapes(n, shape):
    """`tall`: (m, 16) @ (16, 16); `wide`: (16, m) @ (m, 16), a long inner dimension; `matvec`: a
    square matrix times a vector; `stacked`: m products of 16 × 16 matrices."""
    if shape == "tall":
        m = max(1, n // 16)
        a, b = data.random((m, 16), seed=0), data.random((16, 16), seed=1)
        flops = 2 * m * 16 * 16
    elif shape == "wide":
        m = max(1, n // 16)
        a, b = data.random((16, m), seed=0), data.random((m, 16), seed=1)
        flops = 2 * 16 * m * 16
    elif shape == "matvec":
        r = data.side(n)
        a, b = data.random((r, r), seed=0), data.random(r, seed=1)
        flops = 2 * r * r
    else:
        m = max(1, n // 256)
        a, b = data.random((m, 16, 16), seed=0), data.random((m, 16, 16), seed=1)
        flops = 2 * m * 16**3
    return product([a, b], lambda: a @ b, flops)


# --- tensordot ------------------------------------------------------------------------------------

@benchmark("tensordot", complexity="n^1.5", sizes=MSIZES, name="tensordot")
def tensordot_square(n):
    r, a, b = square_pair(n)
    return product([a, b], lambda: np.tensordot(a, b, axes=1), 2 * r**3, ["1"])


@benchmark("tensordot", complexity="n", sizes=RSIZES, name="tensordot (axes=2)")
def tensordot_two(n):
    # The last two axes of a stack (m, 16, 16) against the first two of (16, 16, 16).
    m = max(1, n // 256)
    a, b = data.random((m, 16, 16), seed=0), data.random((16, 16, 16), seed=1)
    return product([a, b], lambda: np.tensordot(a, b, axes=2), 2 * m * 16**3, ["2"])


@benchmark("tensordot_axes", complexity="n^1.5", sizes=MSIZES, name="tensordot (axes=([0],[0]))")
def tensordot_transposed(n):
    # The product of the transpose of `a` with `b`.
    r, a, b = square_pair(n)
    return product([a, b], lambda: np.tensordot(a, b, axes=([0], [0])), 2 * r**3, ["0", "0"])


@benchmark("tensordot_axes", complexity="n", sizes=RSIZES, name="tensordot (axes=([1,0],[0,1]))")
def tensordot_cube(n):
    # NumPy's `Eindot.time_tensordot_a3c_b3c_axes`: two axes of a cube, in the other order.
    c = data.side(n, 3)
    a, b = data.random((c, c, c), seed=0), data.random((c, c, 16), seed=1)
    return product([a, b], lambda: np.tensordot(a, b, axes=([1, 0], [0, 1])), 2 * c**3 * 16,
                   ["1,0", "0,1"])


# --- products of vectors --------------------------------------------------------------------------

def term_flops(dtype):
    """The floating-point operations of one term of a sum of products."""
    return 8 if np.dtype(dtype).kind == "c" else 2


@benchmark("vecdot", complexity="n", sizes=RSIZES, name="vecdot",
           dtype=("float64", "complex128"), where=("square/-1", "square/0", "flat"))
def vecdot(n, dtype, where):
    # Along the rows or the columns of square matrices, or of two vectors.
    shape = (n,) if where == "flat" else data.shape2(n)
    axis = "0" if where == "square/0" else "-1"
    a, b = data.random(shape, dtype, seed=0), data.random(shape, dtype, seed=1)
    return product([a, b], lambda: np.vecdot(a, b, axis=int(axis)), term_flops(dtype) * a.size,
                   [axis])


@benchmark("dot", complexity="n^1.5", sizes=MSIZES, name="dot")
def dot_square(n):
    r, a, b = square_pair(n)
    return product([a, b], lambda: np.dot(a, b), 2 * r**3)


@benchmark("dot", complexity="n", name="dot (vectors)")
def dot_vectors(n):
    a, b = data.random(n, seed=0), data.random(n, seed=1)
    return product([a, b], lambda: np.dot(a, b), 2 * n)


@benchmark("dot", complexity="n", sizes=MSIZES, name="dot (matrix, vector)")
def dot_matvec(n):
    r = data.side(n)
    a, b = data.random((r, r), seed=0), data.random(r, seed=1)
    return product([a, b], lambda: np.dot(a, b), 2 * r * r)


@benchmark("inner", complexity="n^1.5", sizes=MSIZES, name="inner")
def inner_square(n):
    # The product of `a` with the transpose of `b`.
    r, a, b = square_pair(n)
    return product([a, b], lambda: np.inner(a, b), 2 * r**3)


@benchmark("inner", complexity="n", name="inner (vectors)")
def inner_vectors(n):
    a, b = data.random(n, seed=0), data.random(n, seed=1)
    return product([a, b], lambda: np.inner(a, b), 2 * n)


@benchmark("vdot", complexity="n", name="vdot", dtype=("float64", "complex128"))
def vdot(n, dtype):
    # `vdot` conjugates its first argument.
    a, b = data.random(n, dtype, seed=0), data.random(n, dtype, seed=1)
    return product([a, b], lambda: np.vdot(a, b), term_flops(dtype) * n)


# --- outer products -------------------------------------------------------------------------------

@benchmark("kron", complexity="n^2", sizes=(16, 10**2, 10**3), name="kron")
def kron_square(n):
    # Two square matrices: (r², r²) entries, 8 MB for r = 32.
    r, a, b = square_pair(n)
    return product([a, b], lambda: np.kron(a, b), r**4)


@benchmark("kron", complexity="n", sizes=RSIZES, name="kron (2 x 2 blocks)")
def kron_blocks(n):
    # A square matrix by a 2 × 2 one: each entry becomes a block.
    r = data.side(n)
    a, b = data.random((r, r), seed=0), data.random((2, 2), seed=1)
    return product([a, b], lambda: np.kron(a, b), 4 * r * r)


@benchmark("outer", complexity="n^2", sizes=(10, 10**2, 10**3, 3 * 10**3), name="outer")
def outer(n):
    a, b = data.random(n, seed=0), data.random(n, seed=1)
    return product([a, b], lambda: np.outer(a, b), n * n)


# --- trace ----------------------------------------------------------------------------------------

@benchmark("trace", complexity="1", sizes=(10**3, 10**5, 10**7), name="trace",
           layout=("tall", "wide"))
def trace(n, layout):
    # A matrix with 16 columns or 16 rows has 16 diagonal entries, whatever its size: the time
    # should not grow with it.
    a = data.random(data.shape2(n, layout))
    return Case([a], ["0", "0", "1", "none"], lambda: np.trace(a))


@benchmark("trace", complexity="n", sizes=(10**3, 10**5, 10**7), name="trace (stacked)")
def trace_stacked(n):
    # The traces of m matrices 16 × 16 (axes 1 and 2), in NumPy's order of summation.
    m = max(1, n // 256)
    a = data.random((m, 16, 16))
    return Case([a], ["0", "1", "2", "none"], lambda: np.trace(a, axis1=1, axis2=2))
