import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At240 : pairEndpointPart 0 0 240 24=19247883398 := by
  decide +kernel

theorem endpointPair1At240 : pairEndpointPart 1 0 240 24=19327707245 := by
  decide +kernel

theorem endpointPair6At240 : pairEndpointPart 0 3 240 24=19514766065 := by
  decide +kernel

theorem endpointPair7At240 : pairEndpointPart 1 3 240 24=19576580181 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
