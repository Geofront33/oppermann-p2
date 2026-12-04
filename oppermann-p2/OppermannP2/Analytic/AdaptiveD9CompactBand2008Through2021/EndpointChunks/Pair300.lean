import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At300 : pairEndpointPart 0 ⟨0, by decide⟩ 300 12=8345084371 := by
  decide +kernel

theorem endpointPair12At300 : pairEndpointPart 0 ⟨6, by decide⟩ 300 12=8551662778 := by
  decide +kernel

theorem endpointPair1At300 : pairEndpointPart 1 ⟨0, by decide⟩ 300 12=8381734224 := by
  decide +kernel

theorem endpointPair11At300 : pairEndpointPart 1 ⟨5, by decide⟩ 300 12=8552232786 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2008Through2021
