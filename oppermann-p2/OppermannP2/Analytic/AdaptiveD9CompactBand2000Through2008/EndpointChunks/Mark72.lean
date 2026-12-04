import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At72 : markedEndpointPart 0 72 4=337160016116 := by
  decide +kernel

theorem endpointMark1At72 : markedEndpointPart 1 72 4=337120264256 := by
  decide +kernel

theorem endpointMark6At72 : markedEndpointPart 6 72 4=337407264858 := by
  decide +kernel

theorem endpointMark7At72 : markedEndpointPart 7 72 4=337382065252 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
