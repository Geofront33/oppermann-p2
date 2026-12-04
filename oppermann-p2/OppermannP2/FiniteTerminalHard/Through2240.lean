import OppermannP2.FiniteTerminalHard.Through2176

/-! Continue the exact packed hard replay through score 2240. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2240

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2176, 64, 8 from Through2176.output

theorem complete : scan 448 1792 packedSeed = some output :=
  @scan_join 448 1728 64 packedSeed Through2176.output output Through2176.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2240
