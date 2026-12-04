import OppermannP2.HalfGreavesInitial45Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10706169503 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 444853494872 :=
  @joinLow rowCost 1152 0 1536 64 434147325369 10706169503 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10401492698 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 455254987570 :=
  @joinLow rowCost 1152 0 1600 64 444853494872 10401492698 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial45
