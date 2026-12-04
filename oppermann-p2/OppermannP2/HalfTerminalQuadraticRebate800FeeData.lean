import OppermannP2.HalfTerminalQuadraticFeeEnvelope
import OppermannP2.HalfTerminalQuadraticSharedMomentVerified
import OppermannP2.HalfTerminalFiveReceiptArithmetic

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open Lean Elab Term
open private treeExpr from OppermannP2.HalfTerminalQuadraticSharedMomentVerified
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

elab "rebate800FeeTape% " name:str ", " count:num ", " stride:num : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing fee source directory"
  let dir := source / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase"
  let words := count.getNat
  let stepBytes := stride.getNat
  let file ← IO.FS.readBinFile (dir / name.getString)
  unless (stepBytes == 8 || stepBytes == 12) && file.size == stepBytes*words do
    throwError "incorrect fee tape dimensions"
  let groups := (words+9)/10
  let mut bytes := #[]
  for i in [:words] do
    for j in [:8] do
      bytes := bytes.push file[i*stepBytes+j]!
  return treeExpr (ByteArray.mk (bytes ++ Array.replicate (80*groups-bytes.size) 0)) 0 groups

def wordAt (tape : WordTree) (j : ℕ) : ℕ :=
  (tape.lookup (j/10) >>> (64*(j%10))) % 2^64

elab "headCostCheck% " amount:num : term <= expected =>
  checkReceiptEquality expected (mkNatLit amount.getNat)

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData
