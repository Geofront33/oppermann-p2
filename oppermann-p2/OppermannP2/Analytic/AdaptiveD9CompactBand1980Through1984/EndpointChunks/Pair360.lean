import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 18=3399691615 := by
  decide +kernel

theorem endpointPair2At360 : pairEndpointPart 0 ⟨1, by decide⟩ 360 18=3482240376 := by
  decide +kernel

theorem endpointPair1At360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 18=3448238060 := by
  decide +kernel

theorem endpointPair3At360 : pairEndpointPart 1 ⟨1, by decide⟩ 360 18=3524521374 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
