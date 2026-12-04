import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 18=8736766586 := by
  decide +kernel

theorem endpointPair4At360 : pairEndpointPart 0 ⟨2, by decide⟩ 360 18=8878813371 := by
  decide +kernel

theorem endpointPair1At360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 18=8789711052 := by
  decide +kernel

theorem endpointPair3At360 : pairEndpointPart 1 ⟨1, by decide⟩ 360 18=8860590640 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
