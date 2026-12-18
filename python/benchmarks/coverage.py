"""Operations of `numeric-cli` without a benchmark, each with the reason. Every other operation must
have one: `bench.py check` (and `python/test_benchmarks.py`) fails otherwise."""

UNBENCHMARKED = {
    "roundtrip": "reads and writes a file: the file I/O that every case does",
}
