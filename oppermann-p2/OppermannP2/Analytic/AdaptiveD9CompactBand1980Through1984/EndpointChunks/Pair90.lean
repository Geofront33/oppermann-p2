import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 18=10498753805 := by
  decide +kernel

theorem endpointPair2At90 : pairEndpointPart 0 ⟨1, by decide⟩ 90 18=10568993146 := by
  decide +kernel

theorem endpointPair1At90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 18=10551617957 := by
  decide +kernel

theorem endpointPair3At90 : pairEndpointPart 1 ⟨1, by decide⟩ 90 18=10617081698 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
