import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At100 : markedEndpointPart 0 100 4=215672530055 := by
  decide +kernel

theorem endpointMark2At100 : markedEndpointPart 2 100 4=215623230763 := by
  decide +kernel

theorem endpointMark1At100 : markedEndpointPart 1 100 4=215562973358 := by
  decide +kernel

theorem endpointMark3At100 : markedEndpointPart 3 100 4=215528709571 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
