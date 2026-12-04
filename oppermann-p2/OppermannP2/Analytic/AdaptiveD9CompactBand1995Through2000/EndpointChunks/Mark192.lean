import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At192 : markedEndpointPart 0 192 4=77995522085 := by
  decide +kernel

theorem endpointMark4At192 : markedEndpointPart 4 192 4=78145799859 := by
  decide +kernel

theorem endpointMark1At192 : markedEndpointPart 1 192 4=77867179192 := by
  decide +kernel

theorem endpointMark3At192 : markedEndpointPart 3 192 4=77943671411 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
