import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At60 : markedEndpointPart 0 60 4=427170815831 := by
  decide +kernel

theorem endpointMark2At60 : markedEndpointPart 2 60 4=427261461202 := by
  decide +kernel

theorem endpointMark1At60 : markedEndpointPart 1 60 4=427138942366 := by
  decide +kernel

theorem endpointMark3At60 : markedEndpointPart 3 60 4=427234640194 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
