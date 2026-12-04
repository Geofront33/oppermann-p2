import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At200 : markedEndpointPart 0 200 4=73150940988 := by
  decide +kernel

theorem endpointMark1At200 : markedEndpointPart 1 200 4=72940460986 := by
  decide +kernel

theorem endpointMark6At200 : markedEndpointPart 6 200 4=73164103710 := by
  decide +kernel

theorem endpointMark7At200 : markedEndpointPart 7 200 4=73037058624 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
