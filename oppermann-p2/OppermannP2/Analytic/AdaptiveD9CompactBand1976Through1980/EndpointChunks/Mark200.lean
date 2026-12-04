import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At200 : markedEndpointPart 0 200 4=74401916194 := by
  decide +kernel

theorem endpointMark2At200 : markedEndpointPart 2 200 4=74264435266 := by
  decide +kernel

theorem endpointMark1At200 : markedEndpointPart 1 200 4=74129293127 := by
  decide +kernel

theorem endpointMark3At200 : markedEndpointPart 3 200 4=74034001780 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
