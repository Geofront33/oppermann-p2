import OppermannP2.HalfGreavesSixteenthLow0

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14711280319 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88584311628 :=
  @joinLow rowCost 1536 0 256 64 73873031309 14711280319 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13983430912 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102567742540 :=
  @joinLow rowCost 1536 0 320 64 88584311628 13983430912 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13559031822 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116126774362 :=
  @joinLow rowCost 1536 0 384 64 102567742540 13559031822 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12991854296 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129118628658 :=
  @joinLow rowCost 1536 0 448 64 116126774362 12991854296 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Sixteenth
