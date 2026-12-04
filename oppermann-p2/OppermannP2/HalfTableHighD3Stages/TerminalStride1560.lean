import OppermannP2.HalfTableHighD3Stages.TerminalStride1504

namespace OppermannP2.HalfTable.Packed.TerminalStride1560

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 7229, 1504, 56, 8, TerminalStride1504.output

theorem replay_checked : runQuarter4 7229 664 896 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 840 56 _ _ _ TerminalStride1504.replay_checked checked

end OppermannP2.HalfTable.Packed.TerminalStride1560
