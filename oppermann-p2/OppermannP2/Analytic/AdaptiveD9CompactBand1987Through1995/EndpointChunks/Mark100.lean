import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At100 : markedEndpointPart 0 100 4=216104068699 := by
  decide +kernel

theorem endpointMark6At100 : markedEndpointPart 6 100 4=215967397308 := by
  decide +kernel

theorem endpointMark1At100 : markedEndpointPart 1 100 4=215981980442 := by
  decide +kernel

theorem endpointMark7At100 : markedEndpointPart 7 100 4=215888817968 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
