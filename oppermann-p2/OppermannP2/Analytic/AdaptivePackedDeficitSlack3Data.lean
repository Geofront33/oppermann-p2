import OppermannP2.Analytic.AdaptivePackedWideDeficitData

/-! Only the levels below 509 are needed for the extra full-deficit slack. -/
namespace OppermannP2.AdaptivePackedDeficitSlack3

open HalfTable.Packed (Rows)
open AdaptivePackedWidePlan (mask)
open AdaptivePackedWideDeficit (coefficients outputKind)

def input : Rows := (AdaptivePackedAdvance.packSeed 509 (AdaptiveProfileSeeds.deficit true 3)).getD (0,0)

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000
checkAdaptivePacked% 509, 190, 8, (mask 509), coefficients, outputKind, input

end OppermannP2.AdaptivePackedDeficitSlack3
