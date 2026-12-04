import OppermannP2.FiniteTerminalHard.Through1600

/-! Kernel replay of the finite terminal hard prefix through score 1664. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1664

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1600, 64, 8 from Through1600.output

theorem complete : scan 448 1216 packedSeed=some output :=
  @scan_join 448 1152 64 packedSeed Through1600.output output
    Through1600.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1664
