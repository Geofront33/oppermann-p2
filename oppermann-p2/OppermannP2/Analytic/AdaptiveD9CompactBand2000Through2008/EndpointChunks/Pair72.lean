import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At72 : pairEndpointPart 0 0 72 24=27496772400 := by
  decide +kernel

theorem endpointPair1At72 : pairEndpointPart 1 0 72 24=27574013722 := by
  decide +kernel

theorem endpointPair6At72 : pairEndpointPart 0 3 72 24=27696538286 := by
  decide +kernel

theorem endpointPair7At72 : pairEndpointPart 1 3 72 24=27762632693 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
