import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At64 : markedEndpointPart 0 64 4=394128710497 := by
  decide +kernel

theorem endpointMark4At64 : markedEndpointPart 4 64 4=394302726408 := by
  decide +kernel

theorem endpointMark1At64 : markedEndpointPart 1 64 4=394093634029 := by
  decide +kernel

theorem endpointMark3At64 : markedEndpointPart 3 64 4=394181032808 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
