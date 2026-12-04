import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At80 : markedEndpointPart 0 80 4=292118871091 := by
  decide +kernel

theorem endpointMark6At80 : markedEndpointPart 6 80 4=292284731569 := by
  decide +kernel

theorem endpointMark1At80 : markedEndpointPart 1 80 4=292061362390 := by
  decide +kernel

theorem endpointMark7At80 : markedEndpointPart 7 80 4=292247746410 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
