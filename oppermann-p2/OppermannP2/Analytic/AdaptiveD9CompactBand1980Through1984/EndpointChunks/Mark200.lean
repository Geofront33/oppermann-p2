import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At200 : markedEndpointPart 0 200 4=74506699571 := by
  decide +kernel

theorem endpointMark2At200 : markedEndpointPart 2 200 4=74361109362 := by
  decide +kernel

theorem endpointMark1At200 : markedEndpointPart 1 200 4=74232467396 := by
  decide +kernel

theorem endpointMark3At200 : markedEndpointPart 3 200 4=74129330455 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
