"""The benchmarks of `python/benchmarks/` (run by `bench.py`), checked without timing: each case runs
once at the smallest size of its benchmark, in Numeric and in NumPy, and the results must agree; and
every operation of `numeric-bench` must have a benchmark or a stated reason not to."""

import pytest

from benchmarks import core, run

core.load_all()


@pytest.mark.parametrize("bench", core.REGISTRY, ids=lambda b: b.name)
def test_benchmark_agrees_with_numpy(bench):
    for n, params in bench.cases([min(bench.sizes)]):
        r = run.run_case(bench, n, params, 0, timed=False)
        assert run.ok(r), f"{bench.name} {params} n={n}: {r['check']}"


def test_every_operation_has_a_benchmark():
    code, out, err = run.lean(["list"])
    assert code == 0, err
    ops = {line.split("\t")[0] for line in out.splitlines() if line}
    covered = {b.op for b in core.REGISTRY}
    missing = sorted(o for o in ops - covered - set(core.UNBENCHMARKED) if not o.startswith("npbench."))
    assert not missing, f"operations without a benchmark: {' '.join(missing)}"
