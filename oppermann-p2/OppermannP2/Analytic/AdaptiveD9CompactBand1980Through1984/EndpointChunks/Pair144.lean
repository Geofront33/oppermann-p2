import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At144 : pairEndpointPart 0 ⟨0, by decide⟩ 144 18=12050640785 := by
  decide +kernel

theorem endpointPair2At144 : pairEndpointPart 0 ⟨1, by decide⟩ 144 18=12107409600 := by
  decide +kernel

theorem endpointPair1At144 : pairEndpointPart 1 ⟨0, by decide⟩ 144 18=12098382576 := by
  decide +kernel

theorem endpointPair3At144 : pairEndpointPart 1 ⟨1, by decide⟩ 144 18=12151504748 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
