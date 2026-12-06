import Lean
import Lean.Elab.ParseImportsFast

open Lean System

structure SourceRecord where
  source : String
  imports : Array String
  deriving FromJson

private def checked (r : Except String α) : IO α :=
  match r with
  | .ok x => pure x
  | .error err => throw (IO.userError err)

def main (args : List String) : IO UInt32 := do
  let (readImports, name) ← match args with
    | [name] => pure (false, name)
    | ["--read-imports", name] => pure (true, name)
    | _ => throw <| IO.userError "usage: CheckSourcePlan.lean [--read-imports] module-plan.json"
  let plan ← checked (Json.parse (← IO.FS.readFile ⟨name⟩))
  let map ← checked ((← checked (plan.getObjVal? "modules")).getObj?)
  let records ← map.toList.mapM fun (module, data) => do
    return (module, ← checked (fromJson? (α := SourceRecord) data))
  let selected : Std.HashSet String := Std.HashSet.ofList (records.map (·.1))
  let mut edges := 0
  let mut outside : Std.HashSet String := {}
  for (name, entry) in records do
    let file := FilePath.mk entry.source
    unless ← file.pathExists do
      throw <| IO.userError s!"missing source for {name}: {file}"
    let header ← parseImports' (← IO.FS.readFile file) file.toString
    let imports := header.imports.map (·.module.toString)
    if readImports then
      IO.println <| (Json.arr #[toJson name, toJson imports]).compress
      continue
    let planned : Std.HashSet String := Std.HashSet.ofArray entry.imports
    for dependency in imports do
      if selected.contains dependency && !planned.contains dependency then
        throw <| IO.userError s!"{name}: unexpected source import {dependency}"
      if !selected.contains dependency then
        outside := outside.insert dependency
    for dependency in entry.imports do
      unless imports.contains dependency do
        throw <| IO.userError s!"{name}: obsolete planned import {dependency}"
    edges := edges + planned.size
  unless readImports do
    let external ← checked (plan.getObjValAs? (Array String) "external")
    let resolved : Std.HashSet String := Std.HashSet.ofArray external
    for dependency in outside do
      unless resolved.contains dependency do
        throw <| IO.userError s!"unplanned external import: {dependency}"
    for dependency in external do
      unless outside.contains dependency do
        throw <| IO.userError s!"unused external import: {dependency}"
    IO.println s!"Checked {records.length} source headers, {edges} release edges, and {outside.size} external imports."
  return 0
