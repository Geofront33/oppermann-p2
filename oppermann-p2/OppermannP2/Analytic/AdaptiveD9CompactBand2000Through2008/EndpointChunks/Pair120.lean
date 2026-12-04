import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At120 : pairEndpointPart 0 0 120 24=21041416181 := by
  decide +kernel

theorem endpointPair1At120 : pairEndpointPart 1 0 120 24=21120391779 := by
  decide +kernel

theorem endpointPair6At120 : pairEndpointPart 0 3 120 24=21294024282 := by
  decide +kernel

theorem endpointPair7At120 : pairEndpointPart 1 3 120 24=21356219689 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
