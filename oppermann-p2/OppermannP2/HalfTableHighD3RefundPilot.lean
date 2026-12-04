import OppermannP2.HalfTableHighD3QuarterStride

/-! Four extra quarter blocks for the first full-width high pair strip. -/

namespace OppermannP2.HalfTable.Packed.HighD3RefundPilot

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 16000

checkPackedQuarterStrideStage% 7229, 1436, 4, 4, HighD3QuarterStride.output

end OppermannP2.HalfTable.Packed.HighD3RefundPilot
