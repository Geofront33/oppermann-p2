import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At144 : pairEndpointPart 0 0 144 24=18590964746 := by
  decide +kernel

theorem endpointPair1At144 : pairEndpointPart 1 0 144 24=18667018591 := by
  decide +kernel

theorem endpointPair6At144 : pairEndpointPart 0 3 144 24=18837744308 := by
  decide +kernel

theorem endpointPair7At144 : pairEndpointPart 1 3 144 24=18897872789 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
