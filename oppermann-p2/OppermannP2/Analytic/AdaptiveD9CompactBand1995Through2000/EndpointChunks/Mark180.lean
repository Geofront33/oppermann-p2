import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At180 : markedEndpointPart 0 180 4=93975132262 := by
  decide +kernel

theorem endpointMark4At180 : markedEndpointPart 4 180 4=93969001161 := by
  decide +kernel

theorem endpointMark1At180 : markedEndpointPart 1 180 4=93818399946 := by
  decide +kernel

theorem endpointMark3At180 : markedEndpointPart 3 180 4=93816763296 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
