import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At120 : markedEndpointPart 0 120 4=175858025273 := by
  decide +kernel

theorem endpointMark2At120 : markedEndpointPart 2 120 4=175643828973 := by
  decide +kernel

theorem endpointMark1At120 : markedEndpointPart 1 120 4=175651423855 := by
  decide +kernel

theorem endpointMark3At120 : markedEndpointPart 3 120 4=175465789550 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
