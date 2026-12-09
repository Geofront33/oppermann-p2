import Lean
import Lean.Elab.ParseImportsFast

open Lean System

structure ColdSource where
  name : String
  source : String
  sourceRoot : String
  imports : Array String
  deriving ToJson

def sourceRoots (worktree packages : FilePath) (name : Name) : Array FilePath :=
  let proof := worktree / "oppermann-p2"
  match name.getRoot.toString with
  | "OppermannP2" => #[proof]
  | "LegendreP2" => #[worktree / "legendre-p2" / "lean"]
  | "SchoenfeldRH" | "PrimeNumberTheoremAnd" => #[worktree / "vendor" / "schoenfeld-rh-lean"]
  | "Lib" | "New" | "Main" | "Statements" => #[worktree / "vendor" / "grh-compact" / "src"]
  | "Mathlib" => #[packages / "mathlib"]
  | "Aesop" => #[packages / "aesop"]
  | "Batteries" => #[packages / "batteries"]
  | "ImportGraph" => #[packages / "importGraph"]
  | "LeanSearchClient" => #[packages / "LeanSearchClient"]
  | "Plausible" => #[packages / "plausible"]
  | "ProofWidgets" => #[packages / "proofwidgets"]
  | "Qq" => #[packages / "Qq"]
  | "Cli" => #[packages / "Cli"]
  | _ => #[proof / "generated" / "current", proof, proof / "generated" / "spaced", proof / "generated"]

def main (args : List String) : IO UInt32 := do
  let [worktreePath, runPath] := args |
    throw <| IO.userError "Expected the isolated worktree and cold-run directory"
  let worktree : FilePath := ⟨worktreePath⟩
  let run : FilePath := ⟨runPath⟩
  let mut pending := #[(`FourRegimeVerified988, `coldRoot)]
  let mut visited : Std.HashSet Name := {}
  let mut missing : Array String := #[]
  let mut rows : Array ColdSource := #[]
  while let some (name, caller) := pending.back? do
    pending := pending.pop
    unless visited.contains name do
      visited := visited.insert name
      unless ["Init", "Lean", "Std", "Lake"].contains name.getRoot.toString do
        let roots := sourceRoots worktree (run / "packages") name
        let sourceRoot ← roots.findM? (fun dir => (modToFilePath dir name "lean").pathExists)
        if let some sourceRoot := sourceRoot then
          let source := modToFilePath sourceRoot name "lean"
          let header ← parseImports' (← IO.FS.readFile source) source.toString
          let imports := header.imports.map (·.module)
          pending := pending ++ imports.map (·, name)
          rows := rows.push ⟨name.toString, source.toString, sourceRoot.toString,
            imports.map Name.toString⟩
        else
          missing := missing.push s!"{name}, imported by {caller}"
  IO.println s!"Visited {visited.size} source and toolchain modules; found {rows.size} source modules; missing {missing.size}."
  for msg in missing do IO.println msg
  unless missing.isEmpty do return 1
  let file ← IO.FS.Handle.mk (run / "plan.jsonl.tmp") .write
  for row in rows.qsort (fun a b => a.name < b.name) do
    file.putStrLn (toJson row).compress
  file.flush
  IO.FS.rename (run / "plan.jsonl.tmp") (run / "plan.jsonl")
  return 0
