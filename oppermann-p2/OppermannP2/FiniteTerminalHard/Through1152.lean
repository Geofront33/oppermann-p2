import OppermannP2.FiniteTerminalHard.Through1088

/-! Kernel replay of the finite terminal hard prefix through score 1152. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through1152

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 1088, 64, 8 from Through1088.output

theorem complete : scan 448 704 packedSeed=some output :=
  @scan_join 448 640 64 packedSeed Through1088.output output
    Through1088.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through1152
