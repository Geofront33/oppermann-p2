import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At60 : markedEndpointPart 0 60 4=427611138351 := by
  decide +kernel

theorem endpointMark2At60 : markedEndpointPart 2 60 4=427700379875 := by
  decide +kernel

theorem endpointMark1At60 : markedEndpointPart 1 60 4=427578833045 := by
  decide +kernel

theorem endpointMark3At60 : markedEndpointPart 3 60 4=427673197683 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
