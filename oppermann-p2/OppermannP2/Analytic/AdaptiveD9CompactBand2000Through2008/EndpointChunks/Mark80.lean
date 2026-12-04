import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At80 : markedEndpointPart 0 80 4=292533021719 := by
  decide +kernel

theorem endpointMark1At80 : markedEndpointPart 1 80 4=292482955204 := by
  decide +kernel

theorem endpointMark6At80 : markedEndpointPart 6 80 4=292731609855 := by
  decide +kernel

theorem endpointMark7At80 : markedEndpointPart 7 80 4=292699551834 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
