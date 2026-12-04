import OppermannP2.FiniteTerminalHard.Through1664

/-! Continue the exact packed hard replay through score 1728. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1728

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1664, 64, 8 from Through1664.output

theorem complete : scan 448 1280 packedSeed = some output :=
  @scan_join 448 1216 64 packedSeed Through1664.output output Through1664.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1728
