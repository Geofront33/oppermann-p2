import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At64 : markedEndpointPart 0 64 4=393268122394 := by
  decide +kernel

theorem endpointMark2At64 : markedEndpointPart 2 64 4=393355919391 := by
  decide +kernel

theorem endpointMark1At64 : markedEndpointPart 1 64 4=393234977533 := by
  decide +kernel

theorem endpointMark3At64 : markedEndpointPart 3 64 4=393327991380 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
