import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At120 : markedEndpointPart 0 120 4=175800390159 := by
  decide +kernel

theorem endpointMark6At120 : markedEndpointPart 6 120 4=175172015374 := by
  decide +kernel

theorem endpointMark1At120 : markedEndpointPart 1 120 4=175568128441 := by
  decide +kernel

theorem endpointMark7At120 : markedEndpointPart 7 120 4=175022549243 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
