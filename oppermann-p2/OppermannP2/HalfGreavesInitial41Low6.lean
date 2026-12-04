import OppermannP2.HalfGreavesInitial41Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 11249648323 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 457147912800 :=
  @joinLow rowCost 1152 0 1536 64 445898264477 11249648323 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10938338165 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 468086250965 :=
  @joinLow rowCost 1152 0 1600 64 457147912800 10938338165 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial41
