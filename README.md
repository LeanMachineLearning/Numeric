# Numeric

Numeric aims to be Lean's NumPy: an n-dimensional array library for numerical work in Lean, where
every operation comes with theorems that say what it computes.

- Coverage: the [Python array API standard](https://data-apis.org/array-api/latest/) first, then
  more of NumPy.
- Verification: entrywise specifications of every operation, proved for every element type (so
  for `Float` too), and differential tests against a pinned NumPy.
- No dependencies. Numeric is Mathlib-free. The correspondence with Mathlib (`Matrix`,
  `Finset.sum`, …) lives in [NumericTheory](https://github.com/LeanMachineLearning/NumericTheory).

## Status

Planning. See [PLAN.md](PLAN.md) for the design and the milestones.

## License

Apache 2.0, see [LICENSE](LICENSE).
