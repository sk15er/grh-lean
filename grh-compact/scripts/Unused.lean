/-
Lists declarations that the five main theorems never reach.

  lake build
  lake env lean scripts/Unused.lean

Run from the project folder (grh-compact/). Writes unused.csv there.
The results are CANDIDATES: delete a few, rebuild, and keep only what still builds.
-/
import Main
import Lean
open Lean Elab Command

def roots : List Name :=
  [`riemannHypothesis, `riemannZeta_eq_zero_re, `LFunction_ne_zero_of_half_lt_re,
   `LFunction_eq_zero_re, `LFunction_eq_zero_re_of_isPrimitive]

/-- Top-level folders/modules that belong to the project (not Mathlib). -/
def ours (m : Name) : Bool := [`Lib, `New, `Main, `Statements].contains m.getRoot

/-- Every constant mentioned by the type or body of a declaration. -/
def deps (ci : ConstantInfo) : Array Name :=
  let type := ci.type.getUsedConstants
  let body := match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  let extra := match ci with
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo c => #[c.induct]
    | _ => #[]
  type ++ body ++ extra

def reachable (env : Environment) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo : Array Name := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some ci := env.find? n then
        for d in deps ci do
          unless seen.contains d do todo := todo.push d
  return seen

structure Decl where
  name : Name
  mod : Name
  first : Nat
  last : Nat
  used : Bool

def report : CommandElabM Unit := do
  let env ← getEnv
  for r in roots do
    unless env.contains r do throwError "root theorem not found: {r}"
  let seen := reachable env
  let mods := env.header.moduleNames
  let mut decls : Array Decl := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless ours m do continue
    let some r ← liftCoreM <| findDeclarationRanges? n | continue
    decls := decls.push
      { name := n, mod := m, first := r.range.pos.line,
        last := r.range.endPos.line, used := seen.contains n }
  -- One piece of source can create several constants (structures, deriving, ...).
  -- It is only removable if no used constant shares any of its lines.
  let mut live : Std.HashMap Name (Array (Nat × Nat)) := {}
  for d in decls do
    if d.used then
      live := live.insert d.mod ((live.getD d.mod #[]).push (d.first, d.last))
  let dead := decls.filter fun d =>
    !d.used && !(live.getD d.mod #[]).any fun (a, b) => d.first ≤ b && a ≤ d.last
  let dead := dead.qsort fun a b =>
    let x := a.mod.toString
    let y := b.mod.toString
    x < y || (x == y && (a.first < b.first || (a.first == b.first && a.last > b.last)))
  -- Count each source line once.
  let mut csv := "module,first_line,last_line,lines,declaration\n"
  let mut perFile : Std.HashMap Name Nat := {}
  let mut mod := Name.anonymous
  let mut covered := 0
  let mut total := 0
  for d in dead do
    if d.mod != mod then
      mod := d.mod
      covered := 0
    if d.last ≤ covered then continue
    let n := d.last + 1 - max d.first (covered + 1)
    covered := d.last
    total := total + n
    perFile := perFile.insert d.mod (perFile.getD d.mod 0 + n)
    csv := csv ++ s!"{d.mod},{d.first},{d.last},{n},\"{privateToUserName d.name}\"\n"
  IO.FS.writeFile "unused.csv" csv
  IO.println s!"project declarations with source: {decls.size}"
  IO.println s!"candidate unused lines: {total}"
  IO.println "files with the most candidate lines:"
  let top := perFile.toArray.qsort fun a b => a.2 > b.2
  for (m, n) in top.extract 0 20 do
    IO.println s!"  {n}\t{m}"

run_cmd report
