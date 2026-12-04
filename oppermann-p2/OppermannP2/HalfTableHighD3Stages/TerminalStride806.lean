import OppermannP2.HalfTableHighD3TerminalSeed

namespace OppermannP2.HalfTable.Packed.TerminalStride806

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 7229, 742, 64, 8, HighD3TerminalSeed.output

theorem replay_checked : runQuarter4 7229 664 142 HighQuarterSeed664.output = some output :=
  runQuarter4_join 7229 664 78 64 _ _ _ HighD3TerminalSeed.replay_checked checked

end OppermannP2.HalfTable.Packed.TerminalStride806
