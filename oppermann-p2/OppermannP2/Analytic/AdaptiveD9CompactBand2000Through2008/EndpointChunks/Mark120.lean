import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At120 : markedEndpointPart 0 120 4=175059714174 := by
  decide +kernel

theorem endpointMark1At120 : markedEndpointPart 1 120 4=174857544192 := by
  decide +kernel

theorem endpointMark6At120 : markedEndpointPart 6 120 4=174573137009 := by
  decide +kernel

theorem endpointMark7At120 : markedEndpointPart 7 120 4=174443247911 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
