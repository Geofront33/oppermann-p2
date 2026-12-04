import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Data
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.CheckedChoices
import OppermannP2.Analytic.AdaptiveD9PairProfileReuse

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open AdaptiveD9CompactPairBanks

theorem choice_224 : ∀ i : Fin 16, ChoiceCondition (224+i.val) := by
  intro i
  fin_cases i
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 227 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 227 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 229 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 229 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 231 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 231 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 233 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 233 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 234 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 235 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 236 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 237 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 238 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 239 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 240 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 241 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end OppermannP2.AdaptiveD9CompactBand2325Through2354
