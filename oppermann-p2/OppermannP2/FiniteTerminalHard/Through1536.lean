import OppermannP2.FiniteTerminalHard.Through1472

/-! Kernel replay of the finite terminal hard prefix through score 1536. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1536

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1472, 64, 8 from Through1472.output

theorem complete : scan 448 1088 packedSeed=some output :=
  @scan_join 448 1024 64 packedSeed Through1472.output output
    Through1472.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1536
