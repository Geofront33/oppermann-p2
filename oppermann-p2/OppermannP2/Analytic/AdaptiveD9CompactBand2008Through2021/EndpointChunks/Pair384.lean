import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At384 : pairEndpointPart 0 ⟨0, by decide⟩ 384 12=8733980290 := by
  decide +kernel

theorem endpointPair12At384 : pairEndpointPart 0 ⟨6, by decide⟩ 384 12=8943747840 := by
  decide +kernel

theorem endpointPair1At384 : pairEndpointPart 1 ⟨0, by decide⟩ 384 12=8771403951 := by
  decide +kernel

theorem endpointPair11At384 : pairEndpointPart 1 ⟨5, by decide⟩ 384 12=8944514545 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2008Through2021
