import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At60 : markedEndpointPart 0 60 4=428478731045 := by
  decide +kernel

theorem endpointMark4At60 : markedEndpointPart 4 60 4=428654435514 := by
  decide +kernel

theorem endpointMark1At60 : markedEndpointPart 1 60 4=428444205729 := by
  decide +kernel

theorem endpointMark3At60 : markedEndpointPart 3 60 4=428532446598 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
