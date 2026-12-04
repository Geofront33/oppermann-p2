import OppermannP2.FiniteTerminalHard.Through2560

/-! Continue the exact packed hard replay through score 2624. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2624

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2560, 64, 8 from Through2560.output

theorem complete : scan 448 2176 packedSeed = some output :=
  @scan_join 448 2112 64 packedSeed Through2560.output output Through2560.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2624
