import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At128 : markedEndpointPart 0 128 8=323916543265 := by
  decide +kernel

theorem endpointMark1At128 : markedEndpointPart 1 128 8=323566827658 := by
  decide +kernel

theorem endpointMark6At128 : markedEndpointPart 6 128 8=323313782664 := by
  decide +kernel

theorem endpointMark7At128 : markedEndpointPart 7 128 8=323089266282 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
