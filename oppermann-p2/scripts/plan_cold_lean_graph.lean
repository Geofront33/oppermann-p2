import Lean
import Lean.Elab.ParseImportsFast

/-! Read project source headers and external artifact headers using Lean's own import rules. -/
open Lean System

structure ColdModule where
  module : String
  path : String
  owned : Bool
  imports : Array String
  deriving ToJson

private def projectOwns (name : Name) : Bool := name.getRoot == `OppermannP2

private def findModule (name : Name) : IO ColdModule := do
  let owned := projectOwns name
  let path ← if owned then pure (modToFilePath "." name "lean") else findOLean name
  unless ← path.pathExists do
    throw <| IO.userError s!"{name}: missing {path} selected by Lean's namespace search order"
  let imports ← if owned then do
    pure (← parseImports' (← IO.FS.readFile path) path.toString).imports
  else do
    pure (← readModuleData path).1.imports
  return ⟨name.toString, path.toString, owned, imports.map (·.module.toString)⟩

def main (targets : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut pending := (targets.map String.toName).toArray
  let mut visited : Std.HashSet Name := {}
  let mut graph : Array ColdModule := #[]
  while let some name := pending.back? do
    pending := pending.pop
    unless visited.contains name do
      let found ← findModule name
      visited := visited.insert name
      graph := graph.push found
      for imported in found.imports do
        pending := pending.push imported.toName
  IO.println (toJson graph).compress
  return 0
