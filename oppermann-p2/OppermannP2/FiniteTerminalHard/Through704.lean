import OppermannP2.FiniteTerminalHard.Through640

/-! Kernel replay of the finite terminal hard prefix through score 704. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through704

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 640, 64, 8 from Through640.output

theorem complete : scan 448 256 packedSeed=some output :=
  @scan_join 448 192 64 packedSeed Through640.output output
    Through640.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through704
