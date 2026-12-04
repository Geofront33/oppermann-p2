import OppermannP2.HalfTableHighD3RefundPilot

/-! The next reusable aligned cofactor checkpoints for the terminal D9 bands. -/

namespace OppermannP2.HalfTable.Packed.TerminalStride1504

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option trace.Oppermann.packedD3 true

checkPackedQuarterStrideStage% 7229, 1440, 64, 8, HighD3RefundPilot.output

theorem initial : runQuarter4 7229 664 776 HighQuarterSeed664.output=some HighD3RefundPilot.output :=
  runQuarter4_join 7229 664 772 4 _ _ _ HighD3QuarterStride.replay_checked HighD3RefundPilot.checked

theorem replay_checked : runQuarter4 7229 664 840 HighQuarterSeed664.output=some output :=
  runQuarter4_join 7229 664 776 64 _ _ _ initial checked

end OppermannP2.HalfTable.Packed.TerminalStride1504
