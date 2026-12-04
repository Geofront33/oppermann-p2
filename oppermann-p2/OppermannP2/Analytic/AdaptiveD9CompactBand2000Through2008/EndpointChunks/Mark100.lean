import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At100 : markedEndpointPart 0 100 4=216119900870 := by
  decide +kernel

theorem endpointMark1At100 : markedEndpointPart 1 100 4=216025898903 := by
  decide +kernel

theorem endpointMark6At100 : markedEndpointPart 6 100 4=216118136085 := by
  decide +kernel

theorem endpointMark7At100 : markedEndpointPart 7 100 4=216057633489 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
