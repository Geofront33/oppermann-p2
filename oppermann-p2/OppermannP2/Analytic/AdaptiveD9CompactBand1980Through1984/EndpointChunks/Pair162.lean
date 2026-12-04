import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At162 : pairEndpointPart 0 ⟨0, by decide⟩ 162 18=4355400355 := by
  decide +kernel

theorem endpointPair2At162 : pairEndpointPart 0 ⟨1, by decide⟩ 162 18=4440159755 := by
  decide +kernel

theorem endpointPair1At162 : pairEndpointPart 1 ⟨0, by decide⟩ 162 18=4406846484 := by
  decide +kernel

theorem endpointPair3At162 : pairEndpointPart 1 ⟨1, by decide⟩ 162 18=4485276725 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
