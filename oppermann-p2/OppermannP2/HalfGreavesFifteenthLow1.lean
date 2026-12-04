import OppermannP2.HalfGreavesFifteenthLow0

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14683144365 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88328345496 :=
  @joinLow rowCost 1536 0 256 64 73645201131 14683144365 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13955829550 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102284175046 :=
  @joinLow rowCost 1536 0 320 64 88328345496 13955829550 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13531503578 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115815678624 :=
  @joinLow rowCost 1536 0 384 64 102284175046 13531503578 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12964810284 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128780488908 :=
  @joinLow rowCost 1536 0 448 64 115815678624 12964810284 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Fifteenth
