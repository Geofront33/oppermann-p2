import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Data
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.CheckedChoices
import OppermannP2.Analytic.AdaptiveD9PairProfileReuse

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open AdaptiveD9CompactPairBanks

theorem choice_144 : ∀ i : Fin 16, ChoiceCondition (144+i.val) := by
  intro i
  fin_cases i
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 150 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 151 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 152 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 153 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 154 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 169 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end OppermannP2.AdaptiveD9CompactBand2325Through2354
