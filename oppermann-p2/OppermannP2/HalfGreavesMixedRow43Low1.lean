import OppermannP2.HalfGreavesMixedRow43Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15365680575 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89506184262 :=
  @joinLow rowCost 1536 0 256 64 74140503687 15365680575 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14219061747 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103725246009 :=
  @joinLow rowCost 1536 0 320 64 89506184262 14219061747 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13441038400 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 117166284409 :=
  @joinLow rowCost 1536 0 384 64 103725246009 13441038400 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12567993868 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129734278277 :=
  @joinLow rowCost 1536 0 448 64 117166284409 12567993868 throughLow448 low448

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
