import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At360 : pairEndpointPart 0 0 360 24=12036170982 := by
  decide +kernel

theorem endpointPair1At360 : pairEndpointPart 1 0 360 24=12102112562 := by
  decide +kernel

theorem endpointPair6At360 : pairEndpointPart 0 3 360 24=12276414083 := by
  decide +kernel

theorem endpointPair7At360 : pairEndpointPart 1 3 360 24=12325725442 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
