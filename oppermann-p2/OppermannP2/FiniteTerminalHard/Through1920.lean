import OppermannP2.FiniteTerminalHard.Through1856

/-! Continue the exact packed hard replay through score 1920. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1920

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1856, 64, 8 from Through1856.output

theorem complete : scan 448 1472 packedSeed = some output :=
  @scan_join 448 1408 64 packedSeed Through1856.output output Through1856.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1920
