import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At200 : markedEndpointPart 0 200 4=74296641752 := by
  decide +kernel

theorem endpointMark6At200 : markedEndpointPart 6 200 4=73815044141 := by
  decide +kernel

theorem endpointMark1At200 : markedEndpointPart 1 200 4=73975467474 := by
  decide +kernel

theorem endpointMark7At200 : markedEndpointPart 7 200 4=73621193284 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
