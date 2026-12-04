import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At128 : markedEndpointPart 0 128 4=165502001658 := by
  decide +kernel

theorem endpointMark6At128 : markedEndpointPart 6 128 4=164922936361 := by
  decide +kernel

theorem endpointMark1At128 : markedEndpointPart 1 128 4=165271795055 := by
  decide +kernel

theorem endpointMark7At128 : markedEndpointPart 7 128 4=164774543463 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
