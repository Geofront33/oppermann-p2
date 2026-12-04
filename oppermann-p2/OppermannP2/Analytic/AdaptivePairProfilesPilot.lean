import OppermannP2.Analytic.AdaptivePairProfiles

namespace OppermannP2.AdaptivePairProfilesPilot

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

namespace Plain
checkPairSupport% false, 1
end Plain

namespace Penalized
checkPairSupport% true, 1
end Penalized

end OppermannP2.AdaptivePairProfilesPilot
