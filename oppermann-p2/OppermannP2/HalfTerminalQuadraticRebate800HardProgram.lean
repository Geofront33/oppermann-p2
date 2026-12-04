import OppermannP2.HalfTerminalQuadraticHardProgram
import OppermannP2.HalfTerminalQuadraticRebate800HardScan

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open Lean Elab Command

set_option compiler.relaxedMetaCheck true

elab "ordinaryHardReplay% " first:num "," count:num "," stride:num " from " input:term :
    command => liftTermElabM do
  let first := first.getNat
  let count := count.getNat
  let stride := stride.getNat
  unless 0 < count && 0 < stride && first+count ≤ Rebate800Schedule.count do
    throwError "invalid range for the ordinary hard replay"
  HardReplay.emitReplay ``packedHardScan ``packedHardScan_join packedHardScan
    "ordinary hard stage" first count stride input

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
