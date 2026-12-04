import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At128 : markedEndpointPart 0 128 4=165429457101 := by
  decide +kernel

theorem endpointMark4At128 : markedEndpointPart 4 128 4=165055482822 := by
  decide +kernel

theorem endpointMark1At128 : markedEndpointPart 1 128 4=165218784288 := by
  decide +kernel

theorem endpointMark3At128 : markedEndpointPart 3 128 4=165033263421 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
