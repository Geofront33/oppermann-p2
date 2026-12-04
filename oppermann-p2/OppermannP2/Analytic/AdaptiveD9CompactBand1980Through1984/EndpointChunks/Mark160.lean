import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At160 : markedEndpointPart 0 160 4=118653707812 := by
  decide +kernel

theorem endpointMark2At160 : markedEndpointPart 2 160 4=118623276855 := by
  decide +kernel

theorem endpointMark1At160 : markedEndpointPart 1 160 4=118510732059 := by
  decide +kernel

theorem endpointMark3At160 : markedEndpointPart 3 160 4=118499708779 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
