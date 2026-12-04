import OppermannP2.HalfTerminalQuadraticOrdinaryPackedColumns
import OppermannP2.HalfTerminalQuadraticRebate800FirstLower

namespace OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns

open Lean Elab Term
open PackedUnitTruncation.Stage1601 (count)
open private packedWord from OppermannP2.HalfTerminalQuadraticPackedUnitCandidate1601

private partial def projectRoot (directory : System.FilePath) : TermElabM System.FilePath := do
  if directory.fileName == some "OppermannP2" then
    return directory.parent.getD "."
  let some parent := directory.parent | throwError "missing ordinary replay project directory"
  projectRoot parent

private def readColumn (stage columns column : ℕ) (suffix : String) : TermElabM Expr := do
  let some root := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing ordinary replay source directory"
  let path := (← projectRoot root) / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two" /
    s!"stage{stage}-{suffix}.bin"
  let raw ← IO.FS.readBinFile path
  unless raw.size = 8*count*columns && column < columns do
    throwError "incorrect ordinary replay column size"
  return mkRawNatLit (packedWord raw (column*8*count) 0 count)

elab "ordinaryRebateColumn% " stage:num columns:num column:num : term =>
  readColumn stage.getNat columns.getNat column.getNat "marks"

elab "ordinaryRebateEndpoint% " stage:num column:num : term =>
  readColumn stage.getNat 10 column.getNat "endpoint"

end OppermannP2.HalfTerminalQuadratic.OrdinaryPackedRuns
