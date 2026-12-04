import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At52 : markedEndpointPart 0 52 4=511252971899 := by
  decide +kernel

theorem endpointMark2At52 : markedEndpointPart 2 52 4=511342416325 := by
  decide +kernel

theorem endpointMark1At52 : markedEndpointPart 1 52 4=511220633276 := by
  decide +kernel

theorem endpointMark3At52 : markedEndpointPart 3 52 4=511315214287 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
