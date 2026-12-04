import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At192 : markedEndpointPart 0 192 4=77389466891 := by
  decide +kernel

theorem endpointMark2At192 : markedEndpointPart 2 192 4=77424612099 := by
  decide +kernel

theorem endpointMark1At192 : markedEndpointPart 1 192 4=77242652668 := by
  decide +kernel

theorem endpointMark3At192 : markedEndpointPart 3 192 4=77298728759 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
