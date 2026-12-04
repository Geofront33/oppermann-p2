import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At96 : markedEndpointPart 0 96 4=228207245952 := by
  decide +kernel

theorem endpointMark1At96 : markedEndpointPart 1 96 4=228118896413 := by
  decide +kernel

theorem endpointMark6At96 : markedEndpointPart 6 96 4=228227968501 := by
  decide +kernel

theorem endpointMark7At96 : markedEndpointPart 7 96 4=228171165163 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
