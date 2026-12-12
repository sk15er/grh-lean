/-
Finds two kinds of shortening targets:
  1. theorems with exactly the same statement (merge them)
  2. the longest theorems by source lines (shorten these first)

  lake env lean scripts/Targets.lean
-/
import Main
import Lean
open Lean Elab Command

/-- Top-level folders/modules that belong to the project (not Mathlib). -/
def ours (m : Name) : Bool := [`Lib, `New, `Main, `Statements].contains m.getRoot

def report : CommandElabM Unit := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut same : Std.HashMap Expr (Array String) := {}
  let mut long : Array (Nat × String) := #[]
  for (n, ci) in env.constants.toList do
    let .thmInfo t := ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless ours m do continue
    let some r ← liftCoreM <| findDeclarationRanges? n | continue
    let label := s!"{privateToUserName n}  ({m}:{r.range.pos.line})"
    same := same.insert t.type ((same.getD t.type #[]).push label)
    long := long.push (r.range.endPos.line + 1 - r.range.pos.line, label)
  let groups := same.toArray.filterMap fun (_, ls) =>
    if ls.size > 1 then some ls else none
  IO.println s!"groups of identical statements: {groups.size}"
  for g in groups do
    IO.println "---"
    for l in g do IO.println s!"  {l}"
  IO.println "=== 30 longest theorems (lines) ==="
  for (k, l) in (long.qsort fun a b => a.1 > b.1).extract 0 30 do
    IO.println s!"  {k}\t{l}"

run_cmd report
