import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At100 : markedEndpointPart 0 100 4=216158251457 := by
  decide +kernel

theorem endpointMark2At100 : markedEndpointPart 2 100 4=216117505529 := by
  decide +kernel

theorem endpointMark1At100 : markedEndpointPart 1 100 4=216053369177 := by
  decide +kernel

theorem endpointMark3At100 : markedEndpointPart 3 100 4=216027160166 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
