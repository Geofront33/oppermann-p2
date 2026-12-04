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
  let [name] := args | throw <| IO.userError "usage: CheckSourcePlan.lean module-plan.json"
  let plan ← checked (Json.parse (← IO.FS.readFile ⟨name⟩))
  let map ← checked ((← checked (plan.getObjVal? "modules")).getObj?)
  let records ← map.toList.mapM fun (module, data) => do
    return (module, ← checked (fromJson? (α := SourceRecord) data))
  let selected : Std.HashSet String := Std.HashSet.ofList (records.map (·.1))
  let mut edges := 0
  for (name, entry) in records do
    let file := FilePath.mk entry.source
    unless ← file.pathExists do
      throw <| IO.userError s!"missing source for {name}: {file}"
    let header ← parseImports' (← IO.FS.readFile file) file.toString
    let imports := header.imports.map (·.module.toString)
    let planned : Std.HashSet String := Std.HashSet.ofArray entry.imports
    for dependency in imports do
      if selected.contains dependency && !planned.contains dependency then
        throw <| IO.userError s!"{name}: unexpected source import {dependency}"
    for dependency in entry.imports do
      unless imports.contains dependency do
        throw <| IO.userError s!"{name}: obsolete planned import {dependency}"
    edges := edges + planned.size
  IO.println s!"Checked {records.length} source headers and {edges} release dependency edges."
  return 0
