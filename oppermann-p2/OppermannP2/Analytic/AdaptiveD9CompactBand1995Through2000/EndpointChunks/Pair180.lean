import OppermannP2.Analytic.AdaptiveD9CompactBand1995Through2000.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 18=13179184581 := by
  decide +kernel

theorem endpointPair4At180 : pairEndpointPart 0 ⟨2, by decide⟩ 180 18=13344082601 := by
  decide +kernel

theorem endpointPair1At180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 18=13243552133 := by
  decide +kernel

theorem endpointPair3At180 : pairEndpointPart 1 ⟨1, by decide⟩ 180 18=13325828907 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1995Through2000
