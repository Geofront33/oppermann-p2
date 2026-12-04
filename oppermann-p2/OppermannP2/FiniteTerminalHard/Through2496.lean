import OppermannP2.FiniteTerminalHard.Through2432

/-! Continue the exact packed hard replay through score 2496. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through2496

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 2432, 64, 8 from Through2432.output

theorem complete : scan 448 2048 packedSeed = some output :=
  @scan_join 448 1984 64 packedSeed Through2432.output output Through2432.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through2496
