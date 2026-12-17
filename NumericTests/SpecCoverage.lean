/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
import Numeric
import Lean

/-!
# Every operation has a specification

The array operations are the public definitions of the code modules (`Numeric.*` outside
`Numeric.Spec`) whose result type mentions `NDArray` or `AnyNDArray`. For each of them this file
finds the theorems whose statement mentions it, and sorts it into one of three levels:

* `entries`: a theorem gives entries of its result (its statement uses `getElem`);
* `reduced`: a theorem equates it (`op … = rhs`, or `↔`) with an expression of operations of these
  two levels, possibly under hypotheses about them (`f! = r` when `f? = some r`), so that its
  entries follow;
* `stated`: theorems mention it, but none of the above (success conditions, shapes, …);
* `none`: no theorem mentions it.

Independently of these levels, an operation may be a specification with a `@[csimp]` twin: a
`@[csimp]` theorem `@foo = @fooImpl` of the library makes compiled code run `fooImpl` wherever it
calls `foo`. `#spec_coverage` reads these theorems from the compiler's environment extension
(`Lean.Compiler.CSimp.ext`), counts and lists them. The twin `fooImpl` counts as equal to `foo`,
by the `@[csimp]` theorem read from right to left.

`#spec_coverage` prints the operations of the two lower levels and those with a `@[csimp]` twin.
The check below fails when an operation has no theorem at all and is not in `noTheoremExceptions`.
-/

open Lean Elab Command Meta

namespace NumericTests.SpecCoverage

/-- The array types: an operation's result type mentions one of them. -/
def arrayTypes : List Name := [``Numeric.NDArray, ``Numeric.AnyNDArray]

/-- The conclusion of a type, after its binders. -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

/-- The constants of the binder types of a type: its hypotheses. -/
def hypothesisConstants : Expr → Array Name
  | .forallE _ t b _ => t.getUsedConstants ++ hypothesisConstants b
  | _ => #[]

/-- The module that declares a constant. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Whether a module is a code module of the library, not a properties module. -/
def isCodeModule (m : Name) : Bool :=
  (`Numeric).isPrefixOf m && !(`Numeric.Spec).isPrefixOf m

/-- Whether a module belongs to the library. -/
def isLibraryModule (m : Name) : Bool := (`Numeric).isPrefixOf m

/-- Names that are not operations: compiler and elaborator auxiliaries, private names. -/
def isAuxiliary (env : Environment) (n : Name) : Bool :=
  isPrivateName n || n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
    isMatcherCore env n || (n.toString.splitOn "match_").length > 1 ||
    (n.toString.splitOn "proof_").length > 1

/-- The array operations of the code modules. -/
def operations (env : Environment) : Array Name := Id.run do
  let mut ops := #[]
  for (n, ci) in env.constants.toList do
    unless ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if isAuxiliary env n then continue
    if isInstanceCore env n then continue
    -- Structure fields are specified by their structure's laws (e.g. `LawfulHasDType`).
    if env.isProjectionFn n then continue
    unless isCodeModule (moduleOf env n) do continue
    let c := conclusion ci.type
    if c.getUsedConstants.any (arrayTypes.contains ·) then ops := ops.push n
  return ops.qsort (·.toString < ·.toString)

/-- What the library's theorems say about each constant: how many theorems mention it, whether one
of them uses `getElem` (it gives entries), and the constants of the right-hand sides of the
equations whose left-hand side applies it. -/
structure Facts where
  /-- The number of theorems whose statement mentions the constant. -/
  count : Nat := 0
  /-- Whether one of them uses `getElem`. -/
  entries : Bool := false
  /-- The constants of the right-hand sides and of the hypotheses of the equations `c … = rhs` (or
  `↔`): `f! = r` under `f? = some r` reduces `f!` to `f?`. -/
  reducesTo : Array Name := #[]

/-- The facts of the library's theorems about each constant. -/
def facts (env : Environment) : Std.HashMap Name Facts := Id.run do
  let mut m : Std.HashMap Name Facts := {}
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    if isPrivateName n then continue
    unless isLibraryModule (moduleOf env n) do continue
    let used := ci.type.getUsedConstants
    let entries := used.contains ``GetElem.getElem
    for c in used do
      let f := m.getD c {}
      m := m.insert c { f with count := f.count + 1, entries := f.entries || entries }
    let concl := conclusion ci.type
    let sides? : Option (Expr × Expr) :=
      if concl.isAppOfArity ``Eq 3 then some (concl.appFn!.appArg!, concl.appArg!)
      else if concl.isAppOfArity ``Iff 2 then some (concl.appFn!.appArg!, concl.appArg!)
      else none
    if let some (lhs, rhs) := sides? then
      if let .const c _ := lhs.getAppFn then
        let f := m.getD c {}
        m := m.insert c { f with
          reducesTo := f.reducesTo ++ rhs.getUsedConstants ++ hypothesisConstants ci.type }
  return m

/-- The `@[csimp]` theorems of the library, `@foo = @fooImpl`: the specification `foo`, its twin
`fooImpl`, and the theorem, sorted by the name of the specification. -/
def csimpTwins (env : Environment) : Array Compiler.CSimp.Entry :=
  let entries := (Compiler.CSimp.ext.getState env).map.toList.filterMap fun (_, e) =>
    if isLibraryModule (moduleOf env e.thmName) then some e else none
  entries.toArray.qsort (·.fromDeclName.toString < ·.fromDeclName.toString)

/-- The level of an operation's specification. -/
inductive Level where
  /-- A theorem gives the entries of its result. -/
  | entries
  /-- A theorem equates it with an expression of operations specified by entries. -/
  | reduced
  /-- Theorems mention it, but none of the above. -/
  | stated
  /-- No theorem mentions it. -/
  | none
  deriving BEq, Repr

/-- The level of every operation: `entries` and `reduced` are closed under reduction. -/
def levels (env : Environment) : Array (Name × Level) := Id.run do
  let ops := operations env
  let mut fs := facts env
  -- A twin is equal to its specification: the `@[csimp]` theorem read from right to left.
  for e in csimpTwins env do
    let f := fs.getD e.toDeclName {}
    fs := fs.insert e.toDeclName { f with reducesTo := f.reducesTo.push e.fromDeclName }
  let mut covered : Std.HashSet Name := {}
  for op in ops do
    if (fs.getD op {}).entries then covered := covered.insert op
  let mut changed := true
  while changed do
    changed := false
    for op in ops do
      if covered.contains op then continue
      let f := fs.getD op {}
      if f.reducesTo.any (fun c => c != op && covered.contains c) then
        covered := covered.insert op
        changed := true
  return ops.map fun op =>
    let f := fs.getD op {}
    if f.entries then (op, .entries)
    else if covered.contains op then (op, .reduced)
    else if f.count > 0 then (op, .stated)
    else (op, .none)

/-- Operations with no theorem, accepted. Every entry says why. -/
def noTheoremExceptions : List Name := [
  -- Reading `.npy` files: input and output, checked by the differential tests, which read and
  -- write every array they compare.
  ``Numeric.Npy.decode, ``Numeric.AnyNDArray.load, ``Numeric.NDArray.load,
  -- Kernels used by one operation each, and specified through it: `diagMatrix`, `gatherAxis`,
  -- `maskIndex` and `take` unfold them in their proofs.
  ``Numeric.NDArray.diagMatrixAux, ``Numeric.NDArray.gatherAxisAux, ``Numeric.NDArray.maskIndexBy,
  ``Numeric.NDArray.takeBy]

/-- Prints the operations whose specification gives no entries, directly or by reduction, and fails
if one has no theorem and is not an accepted exception. -/
elab "#spec_coverage" : command => do
  let env ← getEnv
  let ls := levels env
  let names (l : Level) := (ls.filter (·.2 == l)).map (·.1)
  let line (ns : Array Name) := "\n".intercalate (ns.toList.map toString)
  let twins := csimpTwins env
  let twinLine := "\n".intercalate <| twins.toList.map fun e =>
    s!"{e.fromDeclName} ↦ {e.toDeclName} ({e.thmName})"
  logInfo m!"{ls.size} operations: {(names .entries).size} with entry theorems, \
    {(names .reduced).size} equal to expressions of those, {(names .stated).size} stated \
    otherwise, {(names .none).size} without theorems. {twins.size} specifications have a \
    `@[csimp]` twin.\n\nStated otherwise:\n{line (names .stated)}\
    \n\nWithout theorems:\n{line (names .none)}\
    \n\nSpecifications with a `@[csimp]` twin:\n{twinLine}"
  let bad := (names .none).filter (!noTheoremExceptions.contains ·)
  unless bad.isEmpty do
    throwError m!"operations without any theorem: {bad.toList}"

end NumericTests.SpecCoverage

#spec_coverage
