# Numeric: plan

Numeric is meant to be Lean's NumPy: an n-dimensional array library that people use for
numerical work, where every operation comes with theorems that say what it computes.
The work is split across two repositories, following
[Hex](https://github.com/leanprover/hex):

- [`Numeric`](https://github.com/LeanMachineLearning/Numeric) is Mathlib-free. It holds the
  arrays, the operations, the I/O and the proofs that need no Mathlib.
- [`NumericTheory`](https://github.com/LeanMachineLearning/NumericTheory) depends on Numeric
  and Mathlib. It identifies Numeric's arrays with Mathlib's objects and transfers Mathlib's
  results to them.

The first coverage target is the
[Python array API standard](https://data-apis.org/array-api/latest/), which NumPy 2 follows.
NumPy-specific functions come after it.

## Scope

In scope for the first release:

- the array object, its dtypes, creation, indexing, broadcasting, elementwise functions,
  reductions, manipulation, searching, sorting, sets and the core linear algebra functions of
  the array API standard;
- reading and writing `.npy` files;
- printing that looks like NumPy's, and Lean syntax for array literals and slicing.

Out of scope for now:

- bounds on floating-point error (planned later, see [Later](#later));
- the optional `linalg` and `fft` extensions of the standard;
- object, string, datetime and structured dtypes, and masked arrays;
- aliasing through in-place writes (`out=`, or `+=` on a view). Numeric arrays are values:
  an update never changes another array. This is a documented difference from NumPy.

The NumPy version used as the reference is pinned. PCG64 pins `numpy==2.5.5`, and Numeric
starts from the same pin. The array API revision is pinned too (2025.12 when this plan was
written).

## What is verified

Since v4.37.0, Lean core defines `Float` and `Float32` arithmetic (`+ − × ÷`, `sqrt`, `fma`),
comparisons and conversions through a logical model of IEEE 754, so facts about them can be
proved; the elementary functions (`exp`, `log`, `sin`, `pow`, …) stay opaque calls of the C
library. Verification targets everything around the arithmetic first, which is where array code
goes wrong: index computations, strides, broadcasting, slicing, axis handling and the order of
evaluation. Facts about float comparisons are proved from core's model
(`Numeric/Properties/FloatOrder.lean`); facts about rounding are left to a library of float theory
(lean-hardware-float, to be adopted: an experiment proved with it that sums of small integer floats
are exact in any order).

1. **Entrywise specification, in Numeric.** Every operation has a theorem that gives each
   entry of the result, stated with `NDArray.get` on multi-indices, for example
   `(a.permuteDims p).get i = a.get (i.permute p⁻¹)`. Every operation also has a theorem
   for the shape of its result. An operation that can fail has a theorem saying exactly when
   it succeeds. `lake test` checks that every operation has a theorem
   (`NumericTests/SpecCoverage.lean`; `COVERAGE.md` gives the counts).
2. **Proofs generic in the element type.** These theorems hold for every element type `α`
   and every element function. In particular they hold for `Float`, with no assumption
   about floating point. A reduction specifies its order of evaluation as part of its
   specification. Order properties (sorted, first maximum) assume lawful comparisons
   (`LawfulSortOrder`, `LawfulNaNOrder`), proved for the integer types, `Bool` and the floats.
3. **Correspondence with Mathlib, in NumericTheory.** It contains:
   - an equivalence between arrays of a fixed shape and functions on the multi-indices of
     that shape;
   - the special cases `Fin n → α` for one dimension and `Matrix (Fin m) (Fin n) α` for two;
   - `sum` and `prod`, along any axes, equal to `Finset.sum` and `Finset.prod` over a commutative
     monoid, and cumulative sums equal to partial sums;
   - `matmul` equal to `Matrix.mul`, and `tensordot` to the corresponding finite sums;
   - `dot`, `inner`, `vdot` and `vecdot` equal to `dotProduct`, products with vectors to `mulVec`
     and `vecMul`, and `trace`, `diagonal`, `diag`, `identity`, `outer`, `kron` equal to their
     `Matrix` counterparts;
   - the arrays of a shape as an `AddCommGroup` and a `Module` whose operations are Numeric's own,
     and the square ones as a `Ring` with `matmul`, equivalent to `Matrix`, with `@[simp]`
     transfer lemmas: Mathlib's laws (associativity of `matmul`, `trace (a b) = trace (b a)`, …)
     then hold for the arrays.
4. **Agreement with NumPy, tested.** This part cannot be proved. A Python harness in Numeric
   uses `hypothesis` to generate shapes, indices and data. It runs each operation in NumPy and
   in a Lean executable, and compares the two results through `.npy` files. Comparisons are
   bitwise for exact operations, and use a tolerance for floating-point reductions only where the
   result depends on the C library or on BLAS. Sums follow NumPy's pairwise order, so they are
   compared bit for bit.

Before an operation's proofs are written, `plausible` property tests compare the
implementation with the specification on small random arrays.

## Repositories

```
                    pinned NumPy (Python)
                            ▲
                            │ differential tests (.npy files)
┌───────────────────────────┴──────────────────────────────┐
│ Numeric                         (no Mathlib)             │
│   Numeric/Shape      shapes, strides, multi-indices      │
│   Numeric/Storage    FloatArray / Array α, kernels       │
│   Numeric/NDArray    <Area>.lean specs, <Area>/Impl code │
│   Numeric/Properties theorems about the operations       │
│   Numeric/DType      dtypes, promotion, casting          │
│   Numeric/IO/Npy     .npy reader and writer              │
│   Numeric/ForLean    facts about Lean core               │
│   NumericTests/      Lean tests, spec coverage           │
│   python/            hypothesis + pytest harness         │
└───────────────────────────▲──────────────────────────────┘
                            │ requires
┌───────────────────────────┴──────────────────────────────┐
│ NumericTheory                   (Numeric + Mathlib)      │
│   equivalences with Pi types and Matrix, transfer        │
│   lemmas, transported algebraic instances                │
└──────────────────────────────────────────────────────────┘
```

Numeric depends on Lean core only. Batteries can be added if a need for it appears.
NumericTheory requires Numeric and Mathlib, and contains only the Mathlib correspondence and
the Mathlib-facing API.

## Design decisions

- **Hex's standards** (decided on 17 December 2026). Numeric and NumericTheory follow the design
  principles and conventions of [Hex](https://github.com/kim-em/hex-dev), the Lean FRO's verified
  computational algebra (`SPEC/design-principles.md`, `PLAN/Conventions.md` there), which share
  Numeric's split between a Mathlib-free library and its theory companion. `AGENTS.md` lists the
  rules in force; `PLAN-specs-as-definitions.md` records the move of the existing operations to
  specifications with proved fast twins, done on 18 December 2026. Two of Numeric's own rules are stricter and stay: no `@[extern]` (Hex admits
  audited ones, with a written contract), and no `sorry` on `main` (Hex admits it in proof
  skeletons).
- **Main type.** `Numeric.NDArray α` has its shape as data and its element type as a Lean type.
  Its entries are stored contiguously, in row-major order. *Changed during M1*: the plan first
  stored NumPy's strides and offset, so that transposes and slices would be views. Arrays are
  values, so views change only speed. The canonical layout makes equality of arrays the equality
  of their shapes and entries (`NDArray.ext`, `DecidableEq`), and most specifications follow from
  `getElem_ofFn`. `reshape` copies nothing.
- **Affine gathers instead of views.** An operation whose source index is affine in the result
  index proves an *affine certificate*: the row-major position of the source entry is
  `o + Σ j_d · stride_d`. It then runs as `gatherAffine`, row by row, with one addition per entry
  and no multi-index computation. Transposes, broadcasts, slices, `expandDims` and the fibers of
  reductions are affine gathers; `matmul` runs a kernel on the broadcast buffers.
- **Shapes are checked when the program runs.** Many NumPy shapes depend on data: a loaded
  `.npy` file, `reshape(-1)`, a boolean mask.
  - Operators (`+`, `*`, matrix product, indexing) are total. Like `arr[i]!`, they panic on
    incompatible shapes.
  - Checked variants return `Except ShapeError`.
  - Theorems about an operator take the shape-compatibility hypothesis.
  - A wrapper `{a : NDArray α // a.shape = s}` with static shapes can come later.
- **Shapes and indices are plain lists of naturals.** A multi-index is a list of naturals with a
  bounds predicate, not a nested `Fin` type. This keeps the proofs about `reshape`,
  `permuteDims` and `tensordot` free of casts between types.
- **Storage.** A `Storage` class specified against `Array α` (`toArray`, with lawful `get`,
  `push` and `empty`) has two kinds of instances:
  - `FloatArray` for `float64`. It is unboxed, whereas `Array Float` boxes every element.
  - `Array α` for the other types (`Storage.array`), for now. `ByteArray`-backed buffers for the
    narrow integer types and `float32` are left for later.

  There is no instance for every type, so that `NDArray (DType.type .float64)` and
  `NDArray Float` use the same buffers. Generic code is marked `@[specialize]`.
- **dtypes.** The array API dtypes: `bool`, `int8` to `int64`, `uint8` to `uint64`,
  `float32`, `float64`, `complex64` and `complex128`.
  - Lean core has no complex floats, so Numeric defines them.
  - A `DType` enumeration and `AnyNDArray := Σ dt : DType, NDArray dt.type` serve `.npy`
    I/O and code that does not know its dtype in advance.
  - The promotion rules of the array API standard are implemented and verified: they are
    commutative, and promotion never loses values.
- **Reductions.** A reduction applies a function `φ` to each fiber (the entries that one output
  entry reduces). `prod` folds the fiber from `1` in row-major order. `sum` follows NumPy's order
  (`python/PAIRWISE.md`): the runs along the last reduced axes are summed pairwise, with 8
  accumulators per block of at most 128 entries, and added in order to `0` (`np.sum([-0.0])` is
  `0.0`); along a kept inner axis, the entries are added one by one. It is a specification with a
  proved `@[csimp]` twin. NumericTheory proves that `sum` and `prod` equal `Finset.sum` and
  `Finset.prod` over commutative monoids, which is false for `Float`, as it should be.
- **Performance.** Numeric is a library to run, so performance is measured from M2 on:
  elementwise operations, reductions and matrix product on 10³ to 10⁷ elements, against NumPy.
  - Updates happen in place when the buffer has a single reference.
  - A BLAS binding for the matrix product may come later. It would be an unverified fast path,
    tested against the verified one.
- **Ergonomics.**
  - `#eval` prints arrays as NumPy does.
  - A literal syntax for nested arrays.
  - Slicing syntax close to Python's: `a⟦1:3, :, ::-1, ..., newaxis⟧`.
  - `NDArray.load` and `NDArray.save` for `.npy` files.
- **Trusted base, written down.** It contains:
  - the Lean compiler;
  - the C implementations behind `FloatArray`, `ByteArray` and float operations;
  - the conversions between floats and their bits, where NaN payloads need care;
  - any binding to C or BLAS.

  `native_decide` is not used in either repository. CI runs `#print axioms` on the main theorems.

## Milestones

The first milestones build a thin slice through every layer. Later ones widen the coverage.

| # | Content | Done when |
|---|---|---|
| M0 | Both repositories, CI with a check that Numeric is Mathlib-free, this plan. Pinned NumPy and array API revision. Python harness skeleton, and a `float64` `.npy` reader and writer. | One array makes a round trip between Lean and NumPy in CI. |
| M1 | Core: shapes, row-major strides, multi-indices, the bijection between flat and multi-indices, `NDArray`, `get`, `ofFn`, `toList`, printing. | The bijection and every buffer access are proved in bounds. |
| M2 | **First slice**: `float64` and `int64`, `reshape`, `permuteDims`, basic slicing, `broadcastTo`, arithmetic with broadcasting, `sum` with `axis` and `keepdims`, 2-D `matmul`, `.npy` I/O. In NumericTheory: the equivalence with `Matrix`, and `matmul` equal to `Matrix.mul`. | Entrywise theorems proved, differential tests pass, first benchmark numbers. |
| M3 | Views and indexing in full: integers, slices with negative steps, `...`, `None`; `expandDims`, `squeeze`, `flip`, `roll`, `moveaxis`; slicing syntax. | Proved and tested against NumPy. |
| M4 | Elementwise functions of the standard (arithmetic, comparison, logical, bitwise, exponential, trigonometric, rounding), `where`, and the statistical reductions (`sum`, `prod`, `min`, `max`, `mean`, `var`, `std`, `cumulativeSum`, `cumulativeProd`), `argmin`, `argmax`, `all`, `any`. | Proved and tested against NumPy. |
| M5 | Linear algebra of the main namespace: `matmul` with promotion of 1-D operands and broadcasting of batch dimensions, `tensordot`, `vecdot`, `matrixTranspose`. In NumericTheory: these as finite sums. | Proved and tested against NumPy. |
| M6 | Indexing by integer arrays and boolean masks; `concat`, `stack`, `unstack`, `tile`, `repeat`; stable `sort` and `argsort`; `searchsorted`, `nonzero`, `unique*`, `isin`. | Proved and tested against NumPy. |
| M7 | All array API dtypes, complex numbers included; type promotion, `astype`, `finfo`, `iinfo`; `.npy` for every dtype, with a proof that reading back a written array gives it back. | Proved and tested against NumPy. |
| M8 | First release: performance work driven by the benchmarks, documentation, a tagged `v0.1.0` of both repositories. | Benchmarks published next to NumPy's. |

## Status

As of 2026-12-18.

| # | Status |
|---|---|
| M0 | Done. Both repositories and their CI; NumPy 2.5.5 pinned; `numeric-cli` and the hypothesis harness (`python/`), run in CI; `.npy` for all dtypes. |
| M1 | Done. Shapes, the row-major bijection, `NDArray`, `ofFn`, extensionality, printing as NumPy's `str` and `repr`. |
| M2 | Done. Broadcasting arithmetic, `reshape`, `permuteDims`, basic indexing, `sum`/`prod` with `axis` and `keepdims`, `matmul`, `.npy`; NumericTheory: vectors, matrices, `Finset.sum`, `Matrix.mul`, `Matrix.transpose`; benchmarks (`numeric-bench`, `python/bench.py`). |
| M3 | Done: full basic indexing and the indexing syntax `a⟦…⟧`, `expandDims`, `squeeze`, `flip` (with `flip_flip`), `roll`, `moveaxis`. |
| M4 | Done. The elementwise functions of the standard (`Numeric/NDArray/Elementwise.lean`, with the float functions core lacks in `Numeric/Scalar/`), `where`, `clip`, and `max`, `min`, `mean`, `var`, `std`, `argmax`, `argmin`, `cumulativeSum`, `cumulativeProd`. Open: `round` with `decimals` (beyond the standard). Done since: promotion of mixed dtypes in every binary function, the complex elementwise functions. |
| M5 | Done. `matmul` with promotion and batch broadcasting, `matrixTranspose`, `tensordot` (integer `axes`), `vecdot`; NumericTheory: `Matrix.mul` and `tensordot` as a finite sum; since, `tensordot` with lists of axes. |
| M6 | Done: `concat`, `stack`, `unstack` (with `stack_unstack`), `tile`, `repeat`; stable `sort`/`argsort` along an axis, proved to permute each lane, sort it and be stable, for lawful orders (NaNs last for floats); `searchsorted`, `nonzero`, `countNonzero`; `unique_values`, `unique_counts`, `unique_inverse`, `unique_all`, `isin`; `take`, `takeAlongAxis`, boolean masks, indexing by one integer array. Since: several index arrays at once (`indexArrays?`), assignment (`setIndex?`, `setMask?`, `setIndexArray?`). Open: `isin` is quadratic. Indices are `NDArray Nat` (written as int64). |
| M7 | Done, except the proof that reading back a written `.npy` gives the array back: complex64 and complex128 (with NumPy's FMA multiplication, Smith division and `abs`), NumPy's promotion `resultType` and the standard's table `promote?` with their properties, `canCast`, `astype`, `finfo`, `iinfo`, arithmetic with promotion on `AnyNDArray`. |
| M8 | In progress. A performance round brought every operation of the benchmark within a factor 2 to 7 of NumPy, with the statements of all theorems unchanged. Before it, several operations were 70 to 330 times slower. The round added proved kernels (`Storage.ufold`, in-place maps and zips, broadcasting row kernels, block copies, in-place reductions and scans, a `matmul` kernel that computes four entries at a time, a merge sort on buffers that makes the same comparisons as `List.mergeSort`); `AGENTS.md` lists them. Since: the operations are short specifications with proved fast twins, in separate files (`PLAN-specs-as-definitions.md`). Next: `where` in place, `ByteArray` storage for the narrow types, documentation, the `v0.1.0` tag. |
| Beyond the standard | In progress: NumPy's core array functions (splitting and stacking, `pad`, `insert`, `delete`, `diagonal`, `trace`, `dot`, `kron`, `median`, `quantile`, the `nan` functions, `histogram`, `isclose`, `put`, …), each proved and tested against NumPy on every dtype; `COVERAGE.md` lists them. |

`COVERAGE.md` lists, function by function, what Numeric covers of the array API standard and of
NumPy, with the departures from NumPy.

### Benchmarks

`numeric-bench` against NumPy 2.5.5 on one machine, float64, best of 5 runs; each operation also
sums its result. Run `lake build numeric-bench && .venv/bin/python python/bench.py`.

| Operation (1000×1000 or 10⁶ entries) | Numeric (ms) | NumPy (ms) | ratio | before the round (ms) |
|---|---|---|---|---|
| elementwise add | 1.53 | 0.60–0.83 | 1.8–2.5 | 2.78 |
| multiply by a scalar | 1.70 | 0.59–0.84 | 2.0–3.1 | 6.22 |
| broadcast add (matrix + row) | 2.76 | 0.75–1.17 | 2.5–3.7 | 6.35 |
| transpose (copy) | 2.82 | 0.84 | 3.4 | 5.03 |
| sum along axis 0 | 0.67 | 0.21 | 3.2 | 3.11 |
| sum along axis 1 | 0.23 | 0.21 | 1.1 | 3.04 |
| sum of all entries | 0.18 | 0.20 | 0.9 | 1.01 |
| slice `[::2]` (copy) | 1.14 | 0.31 | 3.7 | 2.31 |
| matmul 100×100 | 0.19 | 0.05 | 3.8 | 3.53 |
| exp | 5.52 | 4.72 | 1.2 | 6.84 |
| mean along axis 1 | 0.26 | 0.22 | 1.2 | 4.75 |
| max along axis 0 | 0.94 | 0.23 | 4.0 | 5.94 |
| cumulative sum along axis 1 | 1.84 | 2.56 | 0.7 | 246 |
| where (matrix > row) | 8.04 | 1.13 | 7.1 | 216 |
| flip along axis 0 | 1.93 | 0.60 | 3.2 | 108 |
| roll along axis 1 | 1.93 | 0.61 | 3.1 | 113 |
| concat along axis 0 | 2.78 | 1.40 | 2.0 | 345 |
| take 1000 rows | 1.93 | 0.61 | 3.2 | 193 |
| sort along axis 1 | 23.0 | 4.5 | 5.1 | 304 |

The rest of the gap comes from vector instructions and threads (NumPy calls SIMD loops and BLAS;
Lean's C targets generic x86-64), from the out-of-line `push` when a result is built entry by
entry. Sums follow NumPy's pairwise order since 17 December 2026, with 8 accumulators in local
variables and the buffer read at `USize` positions (`Storage.uget`): the sum along the last axis,
the sum of all entries and the mean along the last axis went from 0.54, 0.53 and 0.57 ms with the
former left fold, which was latency-bound, to 0.23, 0.18 and 0.26 ms.

### What the differential tests taught

- Open: `max` of a float32 array whose maximum ties `-0.0` and `0.0` (e.g.
  `[[-0, 0, -1], [-1, -1, -1], [-1, -1, -1]]`) gives `-0.0` in NumPy, whose vectorized reduction
  combines the entries in another order, and `0.0` in Numeric, whose specification is a left fold
  in which the later of two tied entries wins. Found by the `thorough` profile.

- NumPy 2 starts its sums from the identity: `np.sum([-0.0])` is `0.0`, and `np.prod([-0.0])` is
  `-0.0`.
- NumPy's `reshape` treats any negative length as the unknown one, not only `-1`; Numeric does the
  same.
- The sign of a zero sum of products in `matmul`, `tensordot` and `vecdot` depends on NumPy's BLAS
  path; those tests compare zeros up to sign.
- NumPy multiplies complex numbers with fused multiply-adds, divides them with Smith's algorithm,
  and does not compute `abs` with `hypot`. Its promotion is neither a lattice nor associative.
- `maximum` and `minimum` return their second argument on ties (`maximum(0., -0.)` is `-0.`), and
  `cumsum([-0.])` is `[-0.]`.
- Lean's `Float.toBits` and `Float.ofBits` canonicalize NaNs, so the sign of a NaN is lost: `signbit`
  and `copysign` of a negative NaN differ from NumPy.
- NumPy's float64 transcendental functions come from the C library, except `tanh`; its float32 `sin`,
  `exp`, `log` and `tanh` use SIMD code. They are tested within 4 ULPs (8 for float32).
- NumPy 2.5.5's `unique_*` functions do not collapse NaNs, and sort with descending order still
  puts NaNs last.

## Conventions

These are adapted from Hex.

- Numeric never depends on Mathlib. CI fails if Mathlib appears among the built packages or in an
  import.
- NumericTheory contains the Mathlib correspondence and Mathlib-facing API, and nothing that could
  live in Numeric.
- The array representation stays private. The `get` lemmas are the simp normal form.
- Specifications, fast code and properties are separate. `Numeric/NDArray/<Area>.lean` holds an
  area's specifications, their `@[csimp]` theorems and the compositions; `<Area>/Impl.lean`, below
  it, the fast code (twins and buffer kernels); `Numeric/Properties/NDArray/<Area>.lean` the
  theorems about the operations. `lake test` checks where twins and specifications live. The fast
  code is not exposed, so proofs elsewhere (NumericTheory included) use the specifications and their
  properties, and do not depend on how the code computes.
- `native_decide` is banned in both repositories.
- Files use the module system (`module`, `public import`, `@[expose] public section`) and the
  Mathlib copyright header, as RandomDo. Arithmetic goals use `lia`, which replaces `omega`.
- `AGENTS.md` in Numeric lists the conventions for code, specifications and tests.
- Both repositories are tagged together. NumericTheory pins Numeric at the same tag.
- Both track Lean and Mathlib releases together. They started on `v4.37.0-rc1`, like RandomDo,
  PCG64 and Variates, and are on `v4.37.0`.

## Risks

- **Friction with dependent types** in the proofs about `reshape`, `permuteDims` and `tensordot`.
  Lists of naturals as shapes and indices keep it low.
- **Speed of pure Lean loops** compared with NumPy's C loops. It is measured in M2, before
  much code depends on the design.
- **NumPy and the standard change.** Both are pinned and updated deliberately.
- **Scope growth.** An operation counts as done only when it has its specification, its proofs and
  its differential tests.

## Later

- Bounds on floating-point error for `sum`, `dot` and `matmul` (Higham's γₙ bounds), on an IEEE
  model: lean-hardware-float's.
- The `linalg` and `fft` extensions of the standard, correct over exact fields and tested for floats.
- The rest of NumPy's functions beyond the standard (`einsum`, `partition`, `cov`, …), listed in
  `COVERAGE.md`.
- Random arrays (`numpy.random`) built on
  [PCG64](https://github.com/LeanMachineLearning/PCG64) and
  [Variates](https://github.com/LeanMachineLearning/Variates), which reproduce NumPy's generator and
  samplers.

## Prior art

- [TensorLib](https://github.com/leanprover/TensorLib): a verified tensor library in Lean from the
  Lean FRO. Its Python requirements (NumPy, `hypothesis`, `pytest`) point to tests against NumPy.
  It is being archived, and serves as reference only.
- [SciLean](https://github.com/scilean/SciLean) and [NumLean](https://github.com/scilean/NumLean):
  scientific computing in Lean, public since 2026-12-17: typed tensors proved over ℝ and run on
  floats with rounding-error bounds, fast kernels, numerical algorithms and derivatives. They do not
  aim at NumPy semantics; a bridge in NumericTheory is planned.
- [Hex](https://github.com/leanprover/hex): verified computational algebra, the model for the
  split between a Mathlib-free library and its theory companion.
- [lean-hardware-float](https://github.com/kim-em/lean-hardware-float): bit-exact IEEE 754 as x86-64
  and AArch64 compute it, specified over `Rat`, with a bridge to core's `Float`: the planned basis
  of the floating-point specifications.
- [FloatLib](https://arxiv.org/abs/2609.19352): verified floating-point arithmetic in Lean.
