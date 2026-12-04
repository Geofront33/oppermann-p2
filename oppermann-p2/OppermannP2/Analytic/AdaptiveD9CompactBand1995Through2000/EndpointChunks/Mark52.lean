import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At52 : markedEndpointPart 0 52 4=512569682572 := by
  decide +kernel

theorem endpointMark4At52 : markedEndpointPart 4 52 4=512742683738 := by
  decide +kernel

theorem endpointMark1At52 : markedEndpointPart 1 52 4=512534555395 := by
  decide +kernel

theorem endpointMark3At52 : markedEndpointPart 3 52 4=512621447524 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
