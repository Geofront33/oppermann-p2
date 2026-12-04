import OppermannP2.FiniteTerminalHard.Through1792

/-! Continue the exact packed hard replay through score 1856. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1856

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1792, 64, 8 from Through1792.output

theorem complete : scan 448 1408 packedSeed = some output :=
  @scan_join 448 1344 64 packedSeed Through1792.output output Through1792.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1856
