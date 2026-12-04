import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At192 : markedEndpointPart 0 192 4=76944438530 := by
  decide +kernel

theorem endpointMark2At192 : markedEndpointPart 2 192 4=76993211701 := by
  decide +kernel

theorem endpointMark1At192 : markedEndpointPart 1 192 4=76803490070 := by
  decide +kernel

theorem endpointMark3At192 : markedEndpointPart 3 192 4=76872643567 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
