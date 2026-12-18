"""The benchmark registry.

A benchmark is a function that builds a `Case` (input arrays, the command-line arguments of the
`numeric-bench` operation, and the same computation in NumPy) for a size `n` and values of its
parameters. It declares the complexity of the operation in `n`, the number of entries of its main
input; the report checks the measured scaling against it (`AGENTS.md`: benchmarks state their
complexity).

    @benchmark("sum", complexity="n", dtype=["float64", "int64"], axis=[0, 1])
    def sum_axis(n, dtype, axis):
        a = data.random(data.shape2(n), dtype)
        return Case([a], [str(axis), "false"], lambda: np.sum(a, axis=axis))
"""

import dataclasses
import itertools
import math

# The default sizes: per-call overhead, the first-level cache, the second-level cache, memory.
SIZES = (10, 10**3, 10**5, 10**7)

# `n^1.25` and `n^1.75` are for the application kernels (`npbench`), whose number of steps grows with
# their size from one preset to the next.
COMPLEXITIES = {
    "1": lambda n: 1.0,
    "n^0.5": lambda n: n**0.5,
    "n": lambda n: float(n),
    "n log n": lambda n: n * math.log2(max(n, 2)),
    "n^1.25": lambda n: n**1.25,
    "n^1.5": lambda n: n**1.5,
    "n^1.75": lambda n: n**1.75,
    "n^2": lambda n: float(n) ** 2,
}


@dataclasses.dataclass
class Case:
    """One measurement: the inputs of the operation, its other command-line arguments, and the same
    computation in NumPy (a function of no argument, which is what NumPy's timing calls)."""

    inputs: list
    args: list
    numpy: object
    # Floating-point operations of one run, for the report's Gflop/s; `None` if not meaningful.
    flops: float | None = None
    # Compare the results up to the sign of zeros (sums of products whose sign NumPy's BLAS fixes).
    signed_zeros: bool = True
    # The relative tolerance of a `close` result, when the computation rounds differently from
    # NumPy's (iterated kernels); by default 1e-12, and 1e-5 for 32-bit floats.
    rtol: float | None = None
    # The number of entries the case is sized by, when it is not that of the first input (a scalar
    # first operand, a creation function without input).
    entries: int | None = None


@dataclasses.dataclass
class Benchmark:
    name: str
    # The operation of `numeric-bench` (`numeric-bench list`), or `None` for a reference loop.
    op: str | None
    build: object
    complexity: str
    sizes: tuple
    params: dict
    area: str
    # The loop of `NumericBench.Reference` that `numeric-bench reference` times instead of `op`.
    reference: str | None = None

    def combinations(self):
        keys = list(self.params)
        for values in itertools.product(*(self.params[k] for k in keys)):
            yield dict(zip(keys, values))

    def cases(self, sizes=None):
        """The pairs `(n, params)` to measure, for the given sizes (all declared ones by default)."""
        for n in sizes if sizes is not None else self.sizes:
            for p in self.combinations():
                yield n, p


REGISTRY: list[Benchmark] = []


def benchmark(op, *, complexity, sizes=SIZES, name=None, reference=None, **params):
    """Registers a benchmark of the `numeric-bench` operation `op`. The keyword arguments other than
    those named are its parameters, each with the list of its values."""
    if complexity not in COMPLEXITIES:
        raise ValueError(f"unknown complexity {complexity!r}")

    def wrap(build):
        bname = name or build.__name__
        if any(b.name == bname for b in REGISTRY):
            raise ValueError(f"two benchmarks are named {bname}")
        area = build.__module__.rsplit(".", 1)[-1]
        REGISTRY.append(Benchmark(bname, op, build, complexity, tuple(sizes), params, area, reference))
        return build

    return wrap


# Operations without a benchmark, with the reason: `coverage.UNBENCHMARKED`, and the dictionaries
# `UNBENCHMARKED` of the modules of `defs/`.
UNBENCHMARKED: dict[str, str] = {}


def load_all():
    """Imports every module of `defs/` and `npbench`, which register their benchmarks, and collects
    the operations they leave without one."""
    import importlib
    import pkgutil

    from . import coverage, defs
    UNBENCHMARKED.update(coverage.UNBENCHMARKED)
    for m in pkgutil.iter_modules(defs.__path__):
        mod = importlib.import_module(f"{defs.__name__}.{m.name}")
        UNBENCHMARKED.update(getattr(mod, "UNBENCHMARKED", {}))
    from . import npbench  # noqa: F401
    return REGISTRY
