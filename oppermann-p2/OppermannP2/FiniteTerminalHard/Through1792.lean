import OppermannP2.FiniteTerminalHard.Through1728

/-! Continue the exact packed hard replay through score 1792. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1792

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1728, 64, 8 from Through1728.output

theorem complete : scan 448 1344 packedSeed = some output :=
  @scan_join 448 1280 64 packedSeed Through1728.output output Through1728.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1792
