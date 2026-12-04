import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At140 : markedEndpointPart 0 140 4=146464269233 := by
  decide +kernel

theorem endpointMark1At140 : markedEndpointPart 1 140 4=146298034642 := by
  decide +kernel

theorem endpointMark6At140 : markedEndpointPart 6 140 4=146244936333 := by
  decide +kernel

theorem endpointMark7At140 : markedEndpointPart 7 140 4=146138165250 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
