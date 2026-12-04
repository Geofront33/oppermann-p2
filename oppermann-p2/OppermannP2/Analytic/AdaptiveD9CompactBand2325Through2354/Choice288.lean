import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Data
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.CheckedChoices
import OppermannP2.Analytic.AdaptiveD9PairProfileReuse

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open AdaptiveD9CompactPairBanks

theorem choice_288 : ∀ i : Fin 16, ChoiceCondition (288+i.val) := by
  intro i
  fin_cases i
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 286 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 288 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 288 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 290 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 290 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 292 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 292 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 293 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 294 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 295 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 296 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 297 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 298 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 299 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 300 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  · exact ProfileChecked.reuse_profile (AdaptiveD9CompactBand2293Through2325.allChoice 301 (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end OppermannP2.AdaptiveD9CompactBand2325Through2354
