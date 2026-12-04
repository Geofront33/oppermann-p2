import OppermannP2.FiniteTerminalHard.Through2112

/-! Continue the exact packed hard replay through score 2176. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2176

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2112, 64, 8 from Through2112.output

theorem complete : scan 448 1728 packedSeed = some output :=
  @scan_join 448 1664 64 packedSeed Through2112.output output Through2112.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2176
