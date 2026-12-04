import OppermannP2.FiniteTerminalHard.Through2368

/-! Continue the exact packed hard replay through score 2432. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2432

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2368, 64, 8 from Through2368.output

theorem complete : scan 448 1984 packedSeed = some output :=
  @scan_join 448 1920 64 packedSeed Through2368.output output Through2368.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2432
