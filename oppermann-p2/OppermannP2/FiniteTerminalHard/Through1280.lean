import OppermannP2.FiniteTerminalHard.Through1216

/-! Kernel replay of the finite terminal hard prefix through score 1280. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1280

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1216, 64, 8 from Through1216.output

theorem complete : scan 448 832 packedSeed=some output :=
  @scan_join 448 768 64 packedSeed Through1216.output output
    Through1216.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1280
