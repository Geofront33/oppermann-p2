import OppermannP2.FiniteTerminalHard.Through1920

/-! Continue the exact packed hard replay through score 1984. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1984

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1920, 64, 8 from Through1920.output

theorem complete : scan 448 1536 packedSeed = some output :=
  @scan_join 448 1472 64 packedSeed Through1920.output output Through1920.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1984
