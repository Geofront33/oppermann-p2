import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At160 : markedEndpointPart 0 160 4=118983345441 := by
  decide +kernel

theorem endpointMark4At160 : markedEndpointPart 4 160 4=118822218347 := by
  decide +kernel

theorem endpointMark1At160 : markedEndpointPart 1 160 4=118805883054 := by
  decide +kernel

theorem endpointMark3At160 : markedEndpointPart 3 160 4=118726757390 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
