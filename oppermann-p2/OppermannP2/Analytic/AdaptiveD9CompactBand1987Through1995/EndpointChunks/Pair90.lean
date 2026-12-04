import OppermannP2.Analytic.AdaptiveD9CompactBand1987Through1995.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1987Through1995

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 18=11653280815 := by
  decide +kernel

theorem endpointPair6At90 : pairEndpointPart 0 ⟨3, by decide⟩ 90 18=11850352835 := by
  decide +kernel

theorem endpointPair1At90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 18=11710195012 := by
  decide +kernel

theorem endpointPair7At90 : pairEndpointPart 1 ⟨3, by decide⟩ 90 18=11894208108 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1987Through1995
