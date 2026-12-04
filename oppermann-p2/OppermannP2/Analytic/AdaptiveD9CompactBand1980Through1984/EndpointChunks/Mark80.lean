import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At80 : markedEndpointPart 0 80 4=291873864569 := by
  decide +kernel

theorem endpointMark2At80 : markedEndpointPart 2 80 4=291921918876 := by
  decide +kernel

theorem endpointMark1At80 : markedEndpointPart 1 80 4=291819199529 := by
  decide +kernel

theorem endpointMark3At80 : markedEndpointPart 3 80 4=291874759383 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
