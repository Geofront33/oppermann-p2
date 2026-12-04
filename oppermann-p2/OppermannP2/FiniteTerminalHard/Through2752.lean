import OppermannP2.FiniteTerminalHard.Through2688

/-! Continue the exact packed hard replay through score 2752. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2752

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2688, 64, 8 from Through2688.output

theorem complete : scan 448 2304 packedSeed = some output :=
  @scan_join 448 2240 64 packedSeed Through2688.output output Through2688.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2752
