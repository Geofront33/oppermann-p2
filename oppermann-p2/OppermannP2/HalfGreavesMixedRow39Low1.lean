import OppermannP2.HalfGreavesMixedRow39Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15269760990 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88951532977 :=
  @joinLow rowCost 1536 0 256 64 73681771987 15269760990 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14130468032 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103082001009 :=
  @joinLow rowCost 1536 0 320 64 88951532977 14130468032 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13357790282 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116439791291 :=
  @joinLow rowCost 1536 0 384 64 103082001009 13357790282 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12491101718 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128930893009 :=
  @joinLow rowCost 1536 0 448 64 116439791291 12491101718 throughLow448 low448

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
