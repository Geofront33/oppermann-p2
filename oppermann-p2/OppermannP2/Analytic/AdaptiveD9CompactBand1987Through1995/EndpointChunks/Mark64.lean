import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At64 : markedEndpointPart 0 64 4=393666250996 := by
  decide +kernel

theorem endpointMark6At64 : markedEndpointPart 6 64 4=393943299982 := by
  decide +kernel

theorem endpointMark1At64 : markedEndpointPart 1 64 4=393631086717 := by
  decide +kernel

theorem endpointMark7At64 : markedEndpointPart 7 64 4=393922276219 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
