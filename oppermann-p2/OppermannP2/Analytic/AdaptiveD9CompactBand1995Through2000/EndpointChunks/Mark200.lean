import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At200 : markedEndpointPart 0 200 4=73740582673 := by
  decide +kernel

theorem endpointMark4At200 : markedEndpointPart 4 200 4=73402798372 := by
  decide +kernel

theorem endpointMark1At200 : markedEndpointPart 1 200 4=73443662407 := by
  decide +kernel

theorem endpointMark3At200 : markedEndpointPart 3 200 4=73278198262 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
