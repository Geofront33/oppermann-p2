import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At140 : markedEndpointPart 0 140 4=146794356725 := by
  decide +kernel

theorem endpointMark2At140 : markedEndpointPart 2 140 4=146687284527 := by
  decide +kernel

theorem endpointMark1At140 : markedEndpointPart 1 140 4=146628338164 := by
  decide +kernel

theorem endpointMark3At140 : markedEndpointPart 3 140 4=146543889244 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
