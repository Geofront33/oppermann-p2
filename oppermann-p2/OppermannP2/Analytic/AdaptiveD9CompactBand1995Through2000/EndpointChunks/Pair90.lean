import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 18=12025926062 := by
  decide +kernel

theorem endpointPair4At90 : pairEndpointPart 0 ⟨2, by decide⟩ 90 18=12166074289 := by
  decide +kernel

theorem endpointPair1At90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 18=12083220954 := by
  decide +kernel

theorem endpointPair3At90 : pairEndpointPart 1 ⟨1, by decide⟩ 90 18=12153156553 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
