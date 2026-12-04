import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 18=18485402405 := by
  decide +kernel

theorem endpointPair2At180 : pairEndpointPart 0 ⟨1, by decide⟩ 180 18=18560582357 := by
  decide +kernel

theorem endpointPair1At180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 18=18550178806 := by
  decide +kernel

theorem endpointPair3At180 : pairEndpointPart 1 ⟨1, by decide⟩ 180 18=18620358820 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
