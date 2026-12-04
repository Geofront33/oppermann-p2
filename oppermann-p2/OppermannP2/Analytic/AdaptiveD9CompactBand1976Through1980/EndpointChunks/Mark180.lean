import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At180 : markedEndpointPart 0 180 4=92659491044 := by
  decide +kernel

theorem endpointMark2At180 : markedEndpointPart 2 180 4=92724583141 := by
  decide +kernel

theorem endpointMark1At180 : markedEndpointPart 1 180 4=92543330607 := by
  decide +kernel

theorem endpointMark3At180 : markedEndpointPart 3 180 4=92623706553 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
