import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At192 : markedEndpointPart 0 192 4=78039552067 := by
  decide +kernel

theorem endpointMark1At192 : markedEndpointPart 1 192 4=77920653529 := by
  decide +kernel

theorem endpointMark6At192 : markedEndpointPart 6 192 4=78343886286 := by
  decide +kernel

theorem endpointMark7At192 : markedEndpointPart 7 192 4=78265898238 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
