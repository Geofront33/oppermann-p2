import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.Data

namespace OppermannP2.AdaptiveD9CompactBand2293Through2325

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem choice_240 : ∀ i : Fin 16, ChoiceCondition (240+i.val) := by
  decide +kernel

end OppermannP2.AdaptiveD9CompactBand2293Through2325
