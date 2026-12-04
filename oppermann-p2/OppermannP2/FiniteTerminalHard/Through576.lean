import OppermannP2.FiniteTerminalHard.Through512

/-! Kernel replay of the finite terminal hard prefix through score 576. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through576

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 512, 64, 8 from Through512.output

theorem complete : scan 448 128 packedSeed=some output :=
  @scan_join 448 64 64 packedSeed Through512.output output
    Through512.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through576
