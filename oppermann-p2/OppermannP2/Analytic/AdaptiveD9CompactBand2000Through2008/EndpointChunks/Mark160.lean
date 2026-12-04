import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointMark0At160 : markedEndpointPart 0 160 4=118680246883 := by
  decide +kernel

theorem endpointMark1At160 : markedEndpointPart 1 160 4=118536214523 := by
  decide +kernel

theorem endpointMark6At160 : markedEndpointPart 6 160 4=118662956892 := by
  decide +kernel

theorem endpointMark7At160 : markedEndpointPart 7 160 4=118570286471 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2000Through2008
