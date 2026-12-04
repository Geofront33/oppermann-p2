import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At64 : markedEndpointPart 0 64 4=394275952350 := by
  decide +kernel

theorem endpointMark1At64 : markedEndpointPart 1 64 4=394244149963 := by
  decide +kernel

theorem endpointMark6At64 : markedEndpointPart 6 64 4=394564776453 := by
  decide +kernel

theorem endpointMark7At64 : markedEndpointPart 7 64 4=394545774239 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
