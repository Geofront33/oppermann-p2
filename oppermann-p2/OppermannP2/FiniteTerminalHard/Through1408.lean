import OppermannP2.FiniteTerminalHard.Through1344

/-! Kernel replay of the finite terminal hard prefix through score 1408. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1408

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1344, 64, 8 from Through1344.output

theorem complete : scan 448 960 packedSeed=some output :=
  @scan_join 448 896 64 packedSeed Through1344.output output
    Through1344.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1408
