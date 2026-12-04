import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At120 : markedEndpointPart 0 120 4=176353385836 := by
  decide +kernel

theorem endpointMark2At120 : markedEndpointPart 2 120 4=176162640681 := by
  decide +kernel

theorem endpointMark1At120 : markedEndpointPart 1 120 4=176159328460 := by
  decide +kernel

theorem endpointMark3At120 : markedEndpointPart 3 120 4=175995172806 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
