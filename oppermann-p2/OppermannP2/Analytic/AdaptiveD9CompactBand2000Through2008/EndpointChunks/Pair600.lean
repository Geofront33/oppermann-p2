import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At600 : pairEndpointPart 0 0 600 12=3563048502 := by
  decide +kernel

theorem endpointPair1At600 : pairEndpointPart 1 0 600 12=3589183145 := by
  decide +kernel

theorem endpointPair6At600 : pairEndpointPart 0 3 600 12=3666597857 := by
  decide +kernel

theorem endpointPair7At600 : pairEndpointPart 1 3 600 12=3685186946 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
