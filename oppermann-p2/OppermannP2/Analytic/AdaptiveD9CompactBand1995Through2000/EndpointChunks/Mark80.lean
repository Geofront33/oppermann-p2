import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At80 : markedEndpointPart 0 80 4=292490932170 := by
  decide +kernel

theorem endpointMark4At80 : markedEndpointPart 4 80 4=292587739684 := by
  decide +kernel

theorem endpointMark1At80 : markedEndpointPart 1 80 4=292433870468 := by
  decide +kernel

theorem endpointMark3At80 : markedEndpointPart 3 80 4=292482745838 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
