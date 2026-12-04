import OppermannP2.FiniteTerminalHard.Through2240

/-! Continue the exact packed hard replay through score 2304. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2304

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2240, 64, 8 from Through2240.output

theorem complete : scan 448 1856 packedSeed = some output :=
  @scan_join 448 1792 64 packedSeed Through2240.output output Through2240.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2304
