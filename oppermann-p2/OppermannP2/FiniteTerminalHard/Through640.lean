import OppermannP2.FiniteTerminalHard.Through576

/-! Kernel replay of the finite terminal hard prefix through score 640. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through640

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 576, 64, 8 from Through576.output

theorem complete : scan 448 192 packedSeed=some output :=
  @scan_join 448 128 64 packedSeed Through576.output output
    Through576.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through640
