import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At540 : pairEndpointPart 0 0 540 12=3511365114 := by
  decide +kernel

theorem endpointPair1At540 : pairEndpointPart 1 0 540 12=3536876453 := by
  decide +kernel

theorem endpointPair6At540 : pairEndpointPart 0 3 540 12=3612796240 := by
  decide +kernel

theorem endpointPair7At540 : pairEndpointPart 1 3 540 12=3630927756 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
