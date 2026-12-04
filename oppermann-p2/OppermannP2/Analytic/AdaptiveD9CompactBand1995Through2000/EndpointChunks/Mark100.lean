import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At100 : markedEndpointPart 0 100 4=216303921578 := by
  decide +kernel

theorem endpointMark4At100 : markedEndpointPart 4 100 4=216230838455 := by
  decide +kernel

theorem endpointMark1At100 : markedEndpointPart 1 100 4=216195520970 := by
  decide +kernel

theorem endpointMark3At100 : markedEndpointPart 3 100 4=216159759624 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
