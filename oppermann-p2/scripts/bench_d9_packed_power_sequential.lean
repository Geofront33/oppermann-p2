import OppermannP2.Analytic.D9PackedPowerSequential
import OppermannP2.Analytic.D9PackedPowerBank1037Wide
import OppermannP2.HalfTerminalFiveReceiptArithmetic

open Lean Elab Term
open OppermannP2.D9CoarseProfile OppermannP2.BrunBudget.Registry1037Wide
open private bank from OppermannP2.Analytic.D9PackedPowerBank1037Wide
open private checkReceiptEquality from OppermannP2.HalfTerminalFiveReceiptArithmetic

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

elab "timePowerSlice%" label:str : term <= expected => do
  let timer ← IO.monoNanosNow
  let result ← checkReceiptEquality expected (mkConst ``Bool.true)
  let elapsed ← IO.monoNanosNow
  logInfo m!"{label.getString} {(elapsed-timer)/1000} microseconds"
  return result

private theorem indexedFirst : bank.checkSlice entries 0 32=true := timePowerSlice% "Indexed slice 0"
private theorem sequentialFirst : bank.checkSliceSequential entries 0 32=true :=
  timePowerSlice% "Sequential slice 0"

private theorem sequentialLast : bank.checkSliceSequential entries 736 32=true :=
  timePowerSlice% "Sequential slice 736"
private theorem indexedLast : bank.checkSlice entries 736 32=true := timePowerSlice% "Indexed slice 736"

#print axioms indexedLast
#print axioms sequentialLast
