import OppermannP2.FiniteTerminalHard.Through2496

/-! Continue the exact packed hard replay through score 2560. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2560

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2496, 64, 8 from Through2496.output

theorem complete : scan 448 2112 packedSeed = some output :=
  @scan_join 448 2048 64 packedSeed Through2496.output output Through2496.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2560
