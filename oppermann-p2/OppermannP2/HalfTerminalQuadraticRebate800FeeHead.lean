import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape0
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape1
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape2
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape3
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape4
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape5
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape6
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape7
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape8
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape9
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape10
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape11
import OppermannP2.HalfTerminalQuadraticRebate800FeeHeadParts.Tape12

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head

open CompressedTail (headPrefix)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
attribute [local irreducible] headPrefix tape

theorem head_cost (i : Fin 13) : headPrefix (tape i.val)=prices i.val := by
  fin_cases i
  · exact cost0
  · exact cost1
  · exact cost2
  · exact cost3
  · exact cost4
  · exact cost5
  · exact cost6
  · exact cost7
  · exact cost8
  · exact cost9
  · exact cost10
  · exact cost11
  · exact cost12

#print axioms head_cost

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.Head
