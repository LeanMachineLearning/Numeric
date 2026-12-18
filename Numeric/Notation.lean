/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Numeric.NDArray.Index
public import Numeric.Properties.NDArray.Index
import all Numeric.NDArray.Affine
import all Numeric.NDArray.Index
import all Numeric.NDArray.Manipulation

/-!
# Indexing syntax

`a⟦i, start:stop:step, ..., newaxis⟧` is NumPy's basic indexing `a[i, start:stop:step, ..., None]`:
it expands to `NDArray.index! a [...]`, which panics on an invalid index as NumPy raises. Each item is
an integer term, a slice with optional `start`, `stop` and `step` (`:`, `1:`, `:3`, `::-1`,
`1:5:2`), `...`, or `newaxis`.
-/

@[expose] public section

namespace Numeric

/-- An item of the indexing syntax `a⟦…⟧`. -/
declare_syntax_cat ndIndexItem

syntax term : ndIndexItem
syntax "..." : ndIndexItem
syntax "newaxis" : ndIndexItem
syntax (term)? ":" (term)? : ndIndexItem
syntax (term)? ":" (term)? ":" (term)? : ndIndexItem
syntax (term)? "::" (term)? : ndIndexItem

/-- NumPy's basic indexing: `a⟦1, 2:5, ::-1, ..., newaxis⟧`. -/
syntax:max term noWs "⟦" ndIndexItem,* "⟧" : term

open Lean in
/-- `some t`, or `none`. -/
meta def optTerm (t? : Option (TSyntax `term)) : MacroM (TSyntax `term) :=
  match t? with
  | some t => `(some $t)
  | none => `(none)

open Lean in
/-- The `IndexItem` of an item of the indexing syntax. -/
meta def expandIndexItem : TSyntax `ndIndexItem → MacroM (TSyntax `term)
  | `(ndIndexItem| ...) => `(IndexItem.ellipsis)
  | `(ndIndexItem| newaxis) => `(IndexItem.newaxis)
  | `(ndIndexItem| $[$a]? : $[$b]?) => do
    let a ← optTerm a
    let b ← optTerm b
    `(IndexItem.slice { start := $a, stop := $b })
  | `(ndIndexItem| $[$a]? : $[$b]? : $[$c]?) => do
    let a ← optTerm a
    let b ← optTerm b
    let c ← optTerm c
    `(IndexItem.slice { start := $a, stop := $b, step := $c })
  | `(ndIndexItem| $[$a]? :: $[$c]?) => do
    let a ← optTerm a
    let c ← optTerm c
    `(IndexItem.slice { start := $a, step := $c })
  | `(ndIndexItem| $t:term) => `(IndexItem.int $t)
  | _ => Macro.throwUnsupported

macro_rules
  | `($a⟦$items,*⟧) => do
    let items ← items.getElems.mapM expandIndexItem
    `(NDArray.index! $a [$items,*])

end Numeric
