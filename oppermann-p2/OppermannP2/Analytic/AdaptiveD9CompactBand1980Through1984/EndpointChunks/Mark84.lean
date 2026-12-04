import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At84 : markedEndpointPart 0 84 4=273168141001 := by
  decide +kernel

theorem endpointMark2At84 : markedEndpointPart 2 84 4=273197289542 := by
  decide +kernel

theorem endpointMark1At84 : markedEndpointPart 1 84 4=273103150063 := by
  decide +kernel

theorem endpointMark3At84 : markedEndpointPart 3 84 4=273141215872 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
