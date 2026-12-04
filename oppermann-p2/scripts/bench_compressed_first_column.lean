import OppermannP2.HalfTerminalQuadraticCompressedFirstColumnData

/-! Compare exact kernel checks on equal cached address chunks. -/

open Lean Elab Term LegendreP2 LegendreP2.FiniteSieve
open OppermannP2.HalfTerminalQuadratic
open CompressedFirstColumn
open Pilot (firstMarked)
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0

private noncomputable def searchChunk (start : ℕ) : Bool :=
  (List.range 32).all fun j =>
    checkFastStepAt seed saved cached true Grid.Q 0 0 4 firstMarked (address (start+j))

elab "timeCompressedChunk%" label:str : term <= expected => do
  let start ← IO.monoNanosNow
  let receipt ← checkReceiptEquality expected (mkConst ``Bool.true)
  let stop ← IO.monoNanosNow
  logInfo m!"{label.getString} {(stop-start)/1000} microseconds"
  return receipt

private theorem searchFirst : searchChunk 0=true := timeCompressedChunk% "0 search"
private theorem chosenFirst : acceptedFrom saved choices 0 32=true := timeCompressedChunk% "0 directed"

private theorem chosenMiddle : acceptedFrom saved choices 256 32=true := timeCompressedChunk% "256 directed"
private theorem searchMiddle : searchChunk 256=true := timeCompressedChunk% "256 search"

private theorem searchLast : searchChunk 512=true := timeCompressedChunk% "512 search"
private theorem chosenLast : acceptedFrom saved choices 512 32=true := timeCompressedChunk% "512 directed"
