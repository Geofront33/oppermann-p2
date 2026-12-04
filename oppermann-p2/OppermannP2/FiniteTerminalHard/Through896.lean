import OppermannP2.FiniteTerminalHard.Through832

/-! Kernel replay of the finite terminal hard prefix through score 896. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through896

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 832, 64, 8 from Through832.output

theorem complete : scan 448 448 packedSeed=some output :=
  @scan_join 448 384 64 packedSeed Through832.output output
    Through832.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through896
