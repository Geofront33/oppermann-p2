import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At64 : markedEndpointPart 0 64 4=392831269794 := by
  decide +kernel

theorem endpointMark2At64 : markedEndpointPart 2 64 4=392920173201 := by
  decide +kernel

theorem endpointMark1At64 : markedEndpointPart 1 64 4=392798404398 := by
  decide +kernel

theorem endpointMark3At64 : markedEndpointPart 3 64 4=392892473238 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
