import OppermannP2.FiniteTerminalHard.Through704

/-! Kernel replay of the finite terminal hard prefix through score 768. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through768

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 704, 64, 8 from Through704.output

theorem complete : scan 448 320 packedSeed=some output :=
  @scan_join 448 256 64 packedSeed Through704.output output
    Through704.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through768
