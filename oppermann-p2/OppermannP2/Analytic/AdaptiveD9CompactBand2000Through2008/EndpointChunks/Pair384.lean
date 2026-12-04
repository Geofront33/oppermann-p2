import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At384 : pairEndpointPart 0 0 384 24=11453644795 := by
  decide +kernel

theorem endpointPair1At384 : pairEndpointPart 1 0 384 24=11511704490 := by
  decide +kernel

theorem endpointPair6At384 : pairEndpointPart 0 3 384 24=11662063721 := by
  decide +kernel

theorem endpointPair7At384 : pairEndpointPart 1 3 384 24=11705673836 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
