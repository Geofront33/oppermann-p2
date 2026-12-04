import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At180 : markedEndpointPart 0 180 4=93854545905 := by
  decide +kernel

theorem endpointMark1At180 : markedEndpointPart 1 180 4=93725422316 := by
  decide +kernel

theorem endpointMark6At180 : markedEndpointPart 6 180 4=94030280083 := by
  decide +kernel

theorem endpointMark7At180 : markedEndpointPart 7 180 4=93946252674 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
