import OppermannP2.Analytic.AdaptivePairOrders
import OppermannP2.Analytic.AdaptivePackedErrorData

namespace OppermannP2.AdaptivePairErrorPenalty

open AdaptivePackedFirstError (coefficient outputKind seed)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
set_option exponentiation.threshold 10000000 in
checkAdaptivePacked% 625, 248, 4, (AdaptivePairOrders.mask true), coefficient, outputKind, seed

end OppermannP2.AdaptivePairErrorPenalty
