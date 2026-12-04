import OppermannP2.HalfTableHighD3Stages.TerminalStride806

namespace OppermannP2.HalfTable.Packed.TerminalStride870

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 7229, 806, 64, 8, TerminalStride806.output

theorem replay_checked : runQuarter4 7229 664 206 HighQuarterSeed664.output = some output :=
  runQuarter4_join 7229 664 142 64 _ _ _ TerminalStride806.replay_checked checked

end OppermannP2.HalfTable.Packed.TerminalStride870
