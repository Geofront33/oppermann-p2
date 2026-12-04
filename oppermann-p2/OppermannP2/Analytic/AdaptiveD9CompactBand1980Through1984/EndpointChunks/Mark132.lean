import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At132 : markedEndpointPart 0 132 4=159541505415 := by
  decide +kernel

theorem endpointMark2At132 : markedEndpointPart 2 132 4=159388675781 := by
  decide +kernel

theorem endpointMark1At132 : markedEndpointPart 1 132 4=159357290401 := by
  decide +kernel

theorem endpointMark3At132 : markedEndpointPart 3 132 4=159229606930 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
