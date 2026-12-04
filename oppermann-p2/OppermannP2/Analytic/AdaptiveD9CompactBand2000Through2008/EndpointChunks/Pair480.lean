import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At480 : pairEndpointPart 0 0 480 24=10543784856 := by
  decide +kernel

theorem endpointPair1At480 : pairEndpointPart 1 0 480 24=10599717963 := by
  decide +kernel

theorem endpointPair6At480 : pairEndpointPart 0 3 480 24=10746047134 := by
  decide +kernel

theorem endpointPair7At480 : pairEndpointPart 1 3 480 24=10787993202 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
