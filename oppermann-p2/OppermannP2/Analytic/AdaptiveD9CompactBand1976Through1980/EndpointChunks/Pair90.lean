import OppermannP2.Analytic.AdaptiveD9CompactBand1976Through1980.EndpointComputations

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem endpointPair0At90 : pairEndpointPart 0 ⟨0, by decide⟩ 90 18=10289168061 := by
  decide +kernel

theorem endpointPair2At90 : pairEndpointPart 0 ⟨1, by decide⟩ 90 18=10350840734 := by
  decide +kernel

theorem endpointPair1At90 : pairEndpointPart 1 ⟨0, by decide⟩ 90 18=10337286867 := by
  decide +kernel

theorem endpointPair3At90 : pairEndpointPart 1 ⟨1, by decide⟩ 90 18=10394867598 := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand1976Through1980
