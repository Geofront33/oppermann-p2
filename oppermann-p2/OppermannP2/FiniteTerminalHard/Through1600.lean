import OppermannP2.FiniteTerminalHard.Through1536

/-! Kernel replay of the finite terminal hard prefix through score 1600. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1600

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1536, 64, 8 from Through1536.output

theorem complete : scan 448 1152 packedSeed=some output :=
  @scan_join 448 1088 64 packedSeed Through1536.output output
    Through1536.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1600
