import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 18=19170633687 := by
  decide +kernel

theorem endpointPair2At180 : pairEndpointPart 0 ⟨1, by decide⟩ 180 18=19229239470 := by
  decide +kernel

theorem endpointPair1At180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 18=19227817668 := by
  decide +kernel

theorem endpointPair3At180 : pairEndpointPart 1 ⟨1, by decide⟩ 180 18=19282805461 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
