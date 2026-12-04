import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At252 : pairEndpointPart 0 ⟨0, by decide⟩ 252 18=10488780659 := by
  decide +kernel

theorem endpointPair2At252 : pairEndpointPart 0 ⟨1, by decide⟩ 252 18=10547788208 := by
  decide +kernel

theorem endpointPair1At252 : pairEndpointPart 1 ⟨0, by decide⟩ 252 18=10535333404 := by
  decide +kernel

theorem endpointPair3At252 : pairEndpointPart 1 ⟨1, by decide⟩ 252 18=10590398183 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1980Through1984
