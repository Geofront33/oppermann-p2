import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At128 : markedEndpointPart 0 128 4=165308802575 := by
  decide +kernel

theorem endpointMark2At128 : markedEndpointPart 2 128 4=165144198355 := by
  decide +kernel

theorem endpointMark1At128 : markedEndpointPart 1 128 4=165120929927 := by
  decide +kernel

theorem endpointMark3At128 : markedEndpointPart 3 128 4=164982282375 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
