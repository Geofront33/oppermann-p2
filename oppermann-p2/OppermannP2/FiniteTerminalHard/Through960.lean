import OppermannP2.FiniteTerminalHard.Through896

/-! Kernel replay of the finite terminal hard prefix through score 960. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay.Through960

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% 896, 64, 8 from Through896.output

theorem complete : scan 448 512 packedSeed=some output :=
  @scan_join 448 448 64 packedSeed Through896.output output
    Through896.complete checked

#print axioms complete

end OppermannP2.HalfTerminalQuadratic.HardReplay.Through960
