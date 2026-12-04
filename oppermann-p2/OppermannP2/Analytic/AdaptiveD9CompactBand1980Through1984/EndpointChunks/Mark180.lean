import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At180 : markedEndpointPart 0 180 4=93234212494 := by
  decide +kernel

theorem endpointMark2At180 : markedEndpointPart 2 180 4=93295175864 := by
  decide +kernel

theorem endpointMark1At180 : markedEndpointPart 1 180 4=93116567183 := by
  decide +kernel

theorem endpointMark3At180 : markedEndpointPart 3 180 4=93192920540 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
