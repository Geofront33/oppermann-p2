import OppermannP2.HalfGreavesInitial48Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10357143554 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 438092358827 :=
  @joinLow rowCost 1152 0 1536 64 427735215273 10357143554 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10080464695 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 448172823522 :=
  @joinLow rowCost 1152 0 1600 64 438092358827 10080464695 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial48
