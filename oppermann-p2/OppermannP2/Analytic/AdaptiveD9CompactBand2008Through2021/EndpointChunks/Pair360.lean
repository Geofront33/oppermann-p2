import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At360 : pairEndpointPart 0 ⟨0, by decide⟩ 360 12=3822021503 := by
  decide +kernel

theorem endpointPair12At360 : pairEndpointPart 0 ⟨6, by decide⟩ 360 12=4080601446 := by
  decide +kernel

theorem endpointPair1At360 : pairEndpointPart 1 ⟨0, by decide⟩ 360 12=3859955751 := by
  decide +kernel

theorem endpointPair11At360 : pairEndpointPart 1 ⟨5, by decide⟩ 360 12=4073151601 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2008Through2021
