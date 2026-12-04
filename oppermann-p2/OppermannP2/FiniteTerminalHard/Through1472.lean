import OppermannP2.FiniteTerminalHard.Through1408

/-! Kernel replay of the finite terminal hard prefix through score 1472. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1472

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1408, 64, 8 from Through1408.output

theorem complete : scan 448 1024 packedSeed=some output :=
  @scan_join 448 960 64 packedSeed Through1408.output output
    Through1408.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1472
