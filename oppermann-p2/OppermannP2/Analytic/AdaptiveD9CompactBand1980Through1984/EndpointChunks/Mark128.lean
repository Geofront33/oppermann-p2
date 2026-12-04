import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At128 : markedEndpointPart 0 128 4=165889674330 := by
  decide +kernel

theorem endpointMark2At128 : markedEndpointPart 2 128 4=165733697190 := by
  decide +kernel

theorem endpointMark1At128 : markedEndpointPart 1 128 4=165706662518 := by
  decide +kernel

theorem endpointMark3At128 : markedEndpointPart 3 128 4=165575667809 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
