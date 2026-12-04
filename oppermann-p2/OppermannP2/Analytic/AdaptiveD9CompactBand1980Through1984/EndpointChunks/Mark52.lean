import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At52 : markedEndpointPart 0 52 4=511697458650 := by
  decide +kernel

theorem endpointMark2At52 : markedEndpointPart 2 52 4=511785388799 := by
  decide +kernel

theorem endpointMark1At52 : markedEndpointPart 1 52 4=511664633594 := by
  decide +kernel

theorem endpointMark3At52 : markedEndpointPart 3 52 4=511757778371 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
