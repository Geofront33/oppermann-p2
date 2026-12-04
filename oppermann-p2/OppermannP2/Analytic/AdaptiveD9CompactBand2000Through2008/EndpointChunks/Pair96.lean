import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At96 : pairEndpointPart 0 0 96 24=11052394601 := by
  decide +kernel

theorem endpointPair1At96 : pairEndpointPart 1 0 96 24=11115217786 := by
  decide +kernel

theorem endpointPair6At96 : pairEndpointPart 0 3 96 24=11280729130 := by
  decide +kernel

theorem endpointPair7At96 : pairEndpointPart 1 3 96 24=11328195422 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
