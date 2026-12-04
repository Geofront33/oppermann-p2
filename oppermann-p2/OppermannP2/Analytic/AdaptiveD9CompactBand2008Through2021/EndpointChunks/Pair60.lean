import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At60 : pairEndpointPart 0 ⟨0, by decide⟩ 60 12=11561196206 := by
  decide +kernel

theorem endpointPair12At60 : pairEndpointPart 0 ⟨6, by decide⟩ 60 12=11769374864 := by
  decide +kernel

theorem endpointPair1At60 : pairEndpointPart 1 ⟨0, by decide⟩ 60 12=11601388988 := by
  decide +kernel

theorem endpointPair11At60 : pairEndpointPart 1 ⟨5, by decide⟩ 60 12=11773201479 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2008Through2021
