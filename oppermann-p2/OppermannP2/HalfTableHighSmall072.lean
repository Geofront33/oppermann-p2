import OppermannP2.HalfTableHighSeed
import OppermannP2.HalfTablePackedStages

/-! First independent high D3 small-prime stage, through score 72. -/

namespace OppermannP2.HalfTable.Packed.HighSmall072

set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option Elab.async false

checkPackedSmallStage% 28913, 56, 16, 8, HighSeed.seedRow

end OppermannP2.HalfTable.Packed.HighSmall072
