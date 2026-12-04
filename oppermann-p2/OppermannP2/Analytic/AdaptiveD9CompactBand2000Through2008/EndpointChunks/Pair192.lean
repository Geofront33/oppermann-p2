import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At192 : pairEndpointPart 0 0 192 24=24997795986 := by
  decide +kernel

theorem endpointPair1At192 : pairEndpointPart 1 0 192 24=25071368740 := by
  decide +kernel

theorem endpointPair6At192 : pairEndpointPart 0 3 192 24=25195841551 := by
  decide +kernel

theorem endpointPair7At192 : pairEndpointPart 1 3 192 24=25257943307 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
