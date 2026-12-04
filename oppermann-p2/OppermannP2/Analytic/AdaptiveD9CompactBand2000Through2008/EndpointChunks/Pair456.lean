import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At456 : pairEndpointPart 0 0 456 24=6210565216 := by
  decide +kernel

theorem endpointPair1At456 : pairEndpointPart 1 0 456 24=6265366567 := by
  decide +kernel

theorem endpointPair6At456 : pairEndpointPart 0 3 456 24=6435605303 := by
  decide +kernel

theorem endpointPair7At456 : pairEndpointPart 1 3 456 24=6473851931 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
