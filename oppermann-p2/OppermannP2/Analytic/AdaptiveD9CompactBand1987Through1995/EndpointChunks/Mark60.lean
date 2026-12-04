import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At60 : markedEndpointPart 0 60 4=428012110017 := by
  decide +kernel

theorem endpointMark6At60 : markedEndpointPart 6 60 4=428292354437 := by
  decide +kernel

theorem endpointMark1At60 : markedEndpointPart 1 60 4=427977658473 := by
  decide +kernel

theorem endpointMark7At60 : markedEndpointPart 7 60 4=428271834681 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
