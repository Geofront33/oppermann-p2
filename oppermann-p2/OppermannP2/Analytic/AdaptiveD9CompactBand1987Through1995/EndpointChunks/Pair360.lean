import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 18=6300394889 := by
  decide +kernel

theorem endpointPair6At360 : pairEndpointPart 0 ⟨3, by decide⟩ 360 18=6534339506 := by
  decide +kernel

theorem endpointPair1At360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 18=6357319487 := by
  decide +kernel

theorem endpointPair7At360 : pairEndpointPart 1 ⟨3, by decide⟩ 360 18=6574110307 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
