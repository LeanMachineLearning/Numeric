# Plan: specifications as definitions

Numeric follows Hex's standards (`AGENTS.md`), whose first rule makes the public name of an operation
a short specification that the kernel can evaluate, with the fast code in a `*Impl` twin that a
proved `@[csimp]` equality substitutes at compile time. This plan moves Numeric to that shape. The
end state: every array operation is a wrapper, a short composition of specified operations, or a
specification with a proved fast twin; `lake test` checks it; speed and the statements of all
existing theorems are unchanged.

## Where Numeric starts

An inventory of the 524 array definitions of the code modules (17 December 2026):

| Kind | Definitions | Change |
|---|---|---|
| `!` versions and `AnyNDArray` dispatchers | 126 | none: they are short wrappers |
| Short compositions (at most 8 lines, no buffer access) | 271 | review: most already read as specifications |
| Buffer kernels (use `buf`, the constructor or `Storage.*`) | 57 | specification + `@[csimp]` twin |
| Long compositions (more than 8 lines) | 70 | specification + `@[csimp]` twin |

So 126 twins to write (`Npy.decode`, which reads files, stays as it is), by family:

| Family | Twins to write | Short compositions to review |
|---|---|---|
| Gathers and layout | 32 | 45 |
| Zips, maps and broadcasting | 16 | 112 |
| Reductions and scans | 14 | 47 |
| Indexing and assignment | 25 | 23 |
| Order, sets, search, histograms | 21 | 21 |
| Linear algebra and creation | 18 | 21 |

The entry theorems already state what most specifications say (`getElem_*` gives each entry as a
formula, `NDArray.ext` turns it into an equality of arrays), so most `@[csimp]` proofs are short:
the shape theorem, then the entry theorem of the fast version against `getElem_ofFn` or
`getElem_gather` of the specification.

## The pattern

```lean
/-- NumPy's `transpose`: the entry at `j` is the entry of `a` at `j` reversed. -/
@[expose] noncomputable def transpose (a : NDArray α) : NDArray α :=
  a.gather (fun j _ => j.reverse) (…)

/-- `transpose` as an affine gather, row by row. -/
def transposeImpl (a : NDArray α) : NDArray α := …   -- today's definition

@[csimp] theorem transpose_eq_transposeImpl : @transpose = @transposeImpl := by
  funext α _ a; exact NDArray.ext … (getElem_transposeImpl …)
```

- **What a specification may use:** `ofFn`, `gather`, `map`, `full`, other specified operations,
  folds over a fiber or a lane in a fixed order (`List.foldl`, `Fin.foldl`, the pairwise sum),
  `List.mergeSort` on a lane, `Option` for failure. Floating-point operations appear in exactly the
  order of the fast code, since the two must be equal as Lean terms.
- **What it may not use:** buffers, `Storage`, `ufold`, affine certificates, or case splits that
  exist only for speed (`if k + 1 = a.ndim then a else …`).
- **`?` operations:** the specification is `if <success condition> then some (…) else none`; the
  `isSome_*_iff` theorems give the twin's `none` case.
- **Names:** the specification takes the public name; the twin is `fooImpl`. Kernels that are
  already internal (`zipWithRows`, `reduceBlockWith`, …) keep their names as twins of new
  specifications (`zipWith`, `reduce`).
- **Theorems:** existing statements stay, so NumericTheory and users see no change. The entry
  theorems of the old definitions become theorems about `fooImpl`, used once in the `@[csimp]`
  proof; the public theorems follow from the specification, often by `getElem_ofFn`.

## Questions the pilot settles

1. **Module layering.** A `@[csimp]` theorem must be imported wherever a caller is compiled, so it
   cannot live only in a `Numeric/Spec/` file that code modules do not import, and its proof uses
   the twin's entry theorems from that file. Options: an `Impl` module and its properties below the
   public module that states the specification and the `@[csimp]` theorem; or `@[csimp]` theorems in
   the code module with proofs from lemmas placed there. The pilot picks one and `AGENTS.md`
   records it.
2. **Compilation.** `noncomputable` specifications with `@[specialize]` and `@[inline]` twins: check
   in `.lake/build/ir/*.c` that hot loops still have `double` locals and no `lean_apply_*`, and
   that `python/bench.py` is unchanged. `noncomputable` also guarantees that no compiled code runs
   a specification: a missing `@[csimp]` is a compile error, not a slow path.
3. **Visibility.** Specifications must be `@[expose]` for `decide` in other modules, which changes
   `AGENTS.md`'s rule that array operations are not exposed; twins stay unexposed.
4. **Kernel evaluation.** `NumericTests/Decide.lean` evaluates a few specifications by `decide` on
   small integer arrays, to keep them kernel-friendly.

## Phases

0. **Infrastructure and pilot.** The pairwise sum (in progress on branch `pairwise-sum`), then one
   gather (`permuteDims`, `transpose`), one scatter (`setIndex?`) and one lane operation (`sortBy`).
   `NumericTests/SpecCoverage.lean` gains a level for operations with a `@[csimp]` twin (from
   `Lean.Compiler.CSimp`'s environment extension). Exit: the four questions answered in
   `AGENTS.md`, benchmarks unchanged.
1. **The six families,** one agent each, in parallel, in their own worktrees (the modules are
   disjoint): gathers and layout; zips, maps and broadcasting; reductions and scans; indexing and
   assignment; order, sets, search and histograms; linear algebra and creation. Each family ends
   with `lake build --wfail`, `lake test`, the differential tests and a benchmark comparison.
2. **Review of the 271 short compositions:** each either reads as a specification over specified
   operations, or gets a twin (fast paths, index arithmetic). The review records its verdict as a
   list in `NumericTests/SpecCoverage.lean`.
3. **Close.** `lake test` fails on an operation that is neither a wrapper, a reviewed composition,
   nor a specification with a twin. `PLAN.md`, `COVERAGE.md` and `AGENTS.md` describe the result;
   NumericTheory is rebuilt against it (no change expected).

## Size

About 126 twins of 10 to 25 lines each, so 1,500 to 3,000 lines, plus the review and the
infrastructure. The pilot runs alone; the six families then run in one parallel round, merged
family by family so that other work is not blocked for long.

## Risks

| Risk | Sign | Response |
|---|---|---|
| The layering forces large file moves | The pilot's module structure | Decide it on four operations before the families start |
| A `@[csimp]` does not fire in some compiled caller | Compile error on the `noncomputable` specification | Import the `@[csimp]` module there; never make the specification computable |
| Slower code | `bench.py`, the IR of hot loops | Twins keep today's code unchanged; fix before merging the family |
| Specifications too slow for `decide` | `NumericTests/Decide.lean` times out | Simplify the specification, keeping it equal to the twin |
| Floating-point order differs between specification and twin | The `@[csimp]` proof fails | The specification states the twin's order (pairwise sums, row-major folds) |

## Appendix: the twins to write

Numbers in parentheses are the current definition's length in lines.

**Gathers and layout** (32): `argwhereBy` (10), `arraySplit?` (14), `concat?` (13), `concat` (9), `diagLast` (14), `diagMatrixAux` (14), `diagonal?` (35), `gatherAffineRows` (31), `gatherAffine` (10), `gatherAxisAux` (19), `gatherAxis` (9), `gatherMid` (8), `lexsort?` (10), `moveaxes?` (10), `outerWith` (9), `pad?` (11), `padFrom` (9), `permuteDims` (11), `piecesBetween` (10), `repeat?` (21), `repeatBy` (9), `reshape` (6), `roll?` (20), `rollAxisBy` (9), `rollSlabs` (5), `select` (10), `squeeze?` (17), `stack?` (12), `stack` (9), `tile?` (10), `tile` (10), `trimZeros?` (14).

**Zips, maps and broadcasting** (16): `diffStep` (19), `diffWith?` (17), `full` (5), `mapSame` (6), `map` (5), `ofArray` (5), `ofFn` (5), `zipWith3Gen` (10), `zipWith3Rows` (22), `zipWithIntoLeft` (26), `zipWithIntoRight` (26), `zipWithRows` (21), `zipWithSameShapeSame` (8), `zipWithSameShape` (6), `zipWithSame` (12), `zipWith` (13).

**Reductions and scans** (14): `cumulative?` (9), `cumulative` (29), `mapInPlace` (6), `meanBlock` (7), `reduceArg?` (9), `reduceArgBest?` (20), `reduceArgBlock` (13), `reduceBlockWith` (15), `reduceFoldFirstNonempty?` (10), `reduceFoldFirst` (16), `reduceFold` (17), `reduceNonempty?` (10), `reduce` (10), `varMask` (16).

**Indexing and assignment** (25): `deleteTarget` (9), `fillIndexArray?` (10), `indexArraysCore?` (28), `insert?` (33), `maskIndex?` (10), `maskIndexBy` (11), `place?` (9), `put?` (12), `scatterAxis` (18), `scatterBlocks` (14), `scatterIndex` (23), `scatterMask` (9), `setFlat` (5), `setIndex?` (22), `setIndexArray?` (18), `setIndexArray` (19), `setIndex` (19), `setMask?` (28), `setMaskBy` (16), `take?` (18), `takeAlongAxis?` (20), `takeAlongAxis` (20), `takeAlongSame` (10), `takeAxes?` (18), `takeAxes` (21).

**Order, sets, search, histograms** (21): `argsort?` (17), `argsortBy` (8), `bincountWeights?` (13), `digitize?` (12), `isinBy` (4), `mapLanes` (14), `nanmedian?` (15), `nanquantile?` (15), `nonzeroBy` (9), `ofArrayLoop` (4), `ofArrayMap` (3), `quantile?` (12), `searchsortedBy` (11), `searchsortedSorterBy?` (28), `sort?` (12), `sortBy` (8), `uniqueCountsBy` (4), `uniqueCounts` (5), `uniqueIndicesBy` (5), `uniqueInverseBy` (5), `uniqueValuesBy` (5).

**Linear algebra and creation** (18): `arange?` (15), `arangeFill` (10), `arangeFloat?` (13), `geomspace?` (14), `kron` (16), `linspaceBuild` (7), `linspace` (15), `matmul?` (15), `matmulCore` (22), `matmulND?` (11), `meshgrid` (12), `spreadAlong` (24), `tensordotAxes?` (23), `tril?` (9), `tril` (12), `triu?` (9), `triu` (12), `vecdotCore?` (32).

