import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Data
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.CheckedChoices
import OppermannP2.Analytic.AdaptiveD9PairProfileReuse

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open AdaptiveD9CompactPairBanks

theorem choice_64 : ∀ i : Fin 16, ChoiceCondition (64+i.val) := by
  intro i
  fin_cases i
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 70 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 72 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 72 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 74 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 76 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 78 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 80 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · decide +kernel
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 82 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 83 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 84 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 85 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end OppermannP2.AdaptiveD9CompactBand2325Through2354
