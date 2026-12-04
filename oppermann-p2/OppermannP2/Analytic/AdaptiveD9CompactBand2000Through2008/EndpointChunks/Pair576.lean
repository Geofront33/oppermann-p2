import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At576 : pairEndpointPart 0 0 576 12=4228681488 := by
  decide +kernel

theorem endpointPair1At576 : pairEndpointPart 1 0 576 12=4259145473 := by
  decide +kernel

theorem endpointPair6At576 : pairEndpointPart 0 3 576 12=4348969754 := by
  decide +kernel

theorem endpointPair7At576 : pairEndpointPart 1 3 576 12=4370667511 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
