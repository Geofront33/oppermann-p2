import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At24 : pairEndpointPart 0 0 24 24=8227048912 := by
  decide +kernel

theorem endpointPair1At24 : pairEndpointPart 1 0 24 24=8263849483 := by
  decide +kernel

theorem endpointPair6At24 : pairEndpointPart 0 3 24 24=8350146618 := by
  decide +kernel

theorem endpointPair7At24 : pairEndpointPart 1 3 24 24=8378985633 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
