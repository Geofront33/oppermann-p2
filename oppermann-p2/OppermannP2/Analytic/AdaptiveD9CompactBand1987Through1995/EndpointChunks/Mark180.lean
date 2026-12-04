import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At180 : markedEndpointPart 0 180 4=93552839079 := by
  decide +kernel

theorem endpointMark6At180 : markedEndpointPart 6 180 4=93732509870 := by
  decide +kernel

theorem endpointMark1At180 : markedEndpointPart 1 180 4=93421307993 := by
  decide +kernel

theorem endpointMark7At180 : markedEndpointPart 7 180 4=93646178771 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
