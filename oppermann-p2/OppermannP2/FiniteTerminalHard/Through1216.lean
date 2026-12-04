import OppermannP2.FiniteTerminalHard.Through1152

/-! Kernel replay of the finite terminal hard prefix through score 1216. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1216

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1152, 64, 8 from Through1152.output

theorem complete : scan 448 768 packedSeed=some output :=
  @scan_join 448 704 64 packedSeed Through1152.output output
    Through1152.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1216
