import OppermannP2.FiniteIntervalReceipts
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice0
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice16
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice32
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice48
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice64
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice80
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice96
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice112
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice128
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice144
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice160
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice176
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice192
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice208
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice224
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice240
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice256
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice272
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice288
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice304
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice320
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice336
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice352
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice368
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice384
import OppermannP2.Analytic.AdaptiveD9CompactBand2325Through2354.Choice400

namespace OppermannP2.AdaptiveD9CompactBand2325Through2354

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem allChoice (i : ℕ) (lo : 0 ≤ i) (hi : i < 402) : ChoiceCondition i := by
  have accepted : OppermannP2.FiniteIntervalReceipts.Ranges ChoiceCondition 0 [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2] :=
    .cons choice_0 (.cons choice_16 (.cons choice_32 (.cons choice_48 (.cons choice_64 (.cons choice_80 (.cons choice_96 (.cons choice_112 (.cons choice_128 (.cons choice_144 (.cons choice_160 (.cons choice_176 (.cons choice_192 (.cons choice_208 (.cons choice_224 (.cons choice_240 (.cons choice_256 (.cons choice_272 (.cons choice_288 (.cons choice_304 (.cons choice_320 (.cons choice_336 (.cons choice_352 (.cons choice_368 (.cons choice_384 (.cons choice_400 (.nil _))))))))))))))))))))))))))
  exact accepted.atIndex lo hi

#print axioms allChoice

end OppermannP2.AdaptiveD9CompactBand2325Through2354
