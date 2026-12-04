import OppermannP2.FiniteTerminalHard.Through960

/-! Kernel replay of the finite terminal hard prefix through score 1024. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1024

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 960, 64, 8 from Through960.output

theorem complete : scan 448 576 packedSeed=some output :=
  @scan_join 448 512 64 packedSeed Through960.output output
    Through960.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1024
