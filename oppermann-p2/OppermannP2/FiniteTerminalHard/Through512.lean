import OppermannP2.HalfTerminalQuadraticHardProgram

/-! Kernel replay of the finite terminal hard prefix through score 512. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through512

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 448, 64, 8 from packedSeed

theorem complete : scan 448 64 packedSeed=some output := checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through512
