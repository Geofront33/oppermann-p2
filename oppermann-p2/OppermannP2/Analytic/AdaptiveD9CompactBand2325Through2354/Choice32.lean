import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Data
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.CheckedChoices
import OppermannP2.Analytic.AdaptiveD9PairProfileReuse

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open AdaptiveD9CompactPairBanks

theorem choice_32 : ∀ i : Fin 16, ChoiceCondition (32+i.val) := by
  intro i
  fin_cases i
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 36 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 37 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 38 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 39 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 40 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 41 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 42 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 43 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 44 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 45 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 46 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 47 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 48 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 49 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 50 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 51 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end OppermannP2.AdaptiveD9CompactBand2325Through2354
