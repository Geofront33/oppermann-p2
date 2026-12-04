import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At432 : pairEndpointPart 0 0 432 24=11723742901 := by
  decide +kernel

theorem endpointPair1At432 : pairEndpointPart 1 0 432 24=11794155720 := by
  decide +kernel

theorem endpointPair6At432 : pairEndpointPart 0 3 432 24=11990594377 := by
  decide +kernel

theorem endpointPair7At432 : pairEndpointPart 1 3 432 24=12041926284 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
