import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At80 : markedEndpointPart 0 80 4=291438442694 := by
  decide +kernel

theorem endpointMark2At80 : markedEndpointPart 2 80 4=291492302121 := by
  decide +kernel

theorem endpointMark1At80 : markedEndpointPart 1 80 4=291386473297 := by
  decide +kernel

theorem endpointMark3At80 : markedEndpointPart 3 80 4=291447539419 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
