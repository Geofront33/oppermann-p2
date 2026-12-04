import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At432 : pairEndpointPart 0 ⟨0, by decide⟩ 432 18=5217348060 := by
  decide +kernel

theorem endpointPair2At432 : pairEndpointPart 0 ⟨1, by decide⟩ 432 18=5288480482 := by
  decide +kernel

theorem endpointPair1At432 : pairEndpointPart 1 ⟨0, by decide⟩ 432 18=5262538424 := by
  decide +kernel

theorem endpointPair3At432 : pairEndpointPart 1 ⟨1, by decide⟩ 432 18=5328398572 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
