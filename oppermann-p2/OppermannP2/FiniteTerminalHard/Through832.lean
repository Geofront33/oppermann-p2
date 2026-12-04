import OppermannP2.FiniteTerminalHard.Through768

/-! Kernel replay of the finite terminal hard prefix through score 832. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through832

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 768, 64, 8 from Through768.output

theorem complete : scan 448 384 packedSeed=some output :=
  @scan_join 448 320 64 packedSeed Through768.output output
    Through768.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through832
