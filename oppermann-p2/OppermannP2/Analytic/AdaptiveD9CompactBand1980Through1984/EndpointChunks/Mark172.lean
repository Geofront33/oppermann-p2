import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At172 : markedEndpointPart 0 172 4=103481245000 := by
  decide +kernel

theorem endpointMark2At172 : markedEndpointPart 2 172 4=103475217640 := by
  decide +kernel

theorem endpointMark1At172 : markedEndpointPart 1 172 4=103338236928 := by
  decide +kernel

theorem endpointMark3At172 : markedEndpointPart 3 172 4=103351239683 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
