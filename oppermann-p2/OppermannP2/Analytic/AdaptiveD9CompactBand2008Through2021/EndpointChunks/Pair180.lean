import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At180 : pairEndpointPart 0 ⟨0, by decide⟩ 180 12=9471295865 := by
  decide +kernel

theorem endpointPair12At180 : pairEndpointPart 0 ⟨6, by decide⟩ 180 12=9703729507 := by
  decide +kernel

theorem endpointPair1At180 : pairEndpointPart 1 ⟨0, by decide⟩ 180 12=9512230844 := by
  decide +kernel

theorem endpointPair11At180 : pairEndpointPart 1 ⟨5, by decide⟩ 180 12=9703984411 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2008Through2021
