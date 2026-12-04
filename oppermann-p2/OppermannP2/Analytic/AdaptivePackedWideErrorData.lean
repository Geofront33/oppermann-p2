import OppermannP2.Analytic.AdaptivePackedErrorData
import OppermannP2.Analytic.AdaptivePackedWidePlan

namespace OppermannP2.AdaptivePackedWideError

open AdaptivePackedWidePlan (mask)
open AdaptivePackedFirstError (coefficient outputKind seed)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
set_option exponentiation.threshold 10000000 in
checkAdaptivePacked% 833, 190, 8, (mask 833), coefficient, outputKind, seed

end OppermannP2.AdaptivePackedWideError
