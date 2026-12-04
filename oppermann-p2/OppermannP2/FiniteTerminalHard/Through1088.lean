import OppermannP2.FiniteTerminalHard.Through1024

/-! Kernel replay of the finite terminal hard prefix through score 1088. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1088

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1024, 64, 8 from Through1024.output

theorem complete : scan 448 640 packedSeed=some output :=
  @scan_join 448 576 64 packedSeed Through1024.output output
    Through1024.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1088
