import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At120 : markedEndpointPart 0 120 4=175714689712 := by
  decide +kernel

theorem endpointMark4At120 : markedEndpointPart 4 120 4=175241361480 := by
  decide +kernel

theorem endpointMark1At120 : markedEndpointPart 1 120 4=175483523557 := by
  decide +kernel

theorem endpointMark3At120 : markedEndpointPart 3 120 4=175248424299 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
