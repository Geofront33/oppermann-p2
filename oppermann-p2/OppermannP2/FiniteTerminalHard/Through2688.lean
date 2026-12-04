import OppermannP2.FiniteTerminalHard.Through2624

/-! Continue the exact packed hard replay through score 2688. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2688

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2624, 64, 8 from Through2624.output

theorem complete : scan 448 2240 packedSeed = some output :=
  @scan_join 448 2176 64 packedSeed Through2624.output output Through2624.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2688
