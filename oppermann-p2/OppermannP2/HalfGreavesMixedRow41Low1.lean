import OppermannP2.HalfGreavesMixedRow41Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15318670512 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89234569848 :=
  @joinLow rowCost 1536 0 256 64 73915899336 15318670512 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14175601965 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103410171813 :=
  @joinLow rowCost 1536 0 320 64 89234569848 14175601965 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13400143381 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116810315194 :=
  @joinLow rowCost 1536 0 384 64 103410171813 13400143381 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12530141107 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129340456301 :=
  @joinLow rowCost 1536 0 448 64 116810315194 12530141107 throughLow448 low448

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
