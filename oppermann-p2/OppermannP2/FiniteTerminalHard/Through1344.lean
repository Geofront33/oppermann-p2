import OppermannP2.FiniteTerminalHard.Through1280

/-! Kernel replay of the finite terminal hard prefix through score 1344. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1344

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1280, 64, 8 from Through1280.output

theorem complete : scan 448 896 packedSeed=some output :=
  @scan_join 448 832 64 packedSeed Through1280.output output
    Through1280.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1344
