import OppermannP2.HalfGreavesInitial46Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10572350814 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 442343842752 :=
  @joinLow rowCost 1152 0 1536 64 431771491938 10572350814 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10281942168 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 452625784920 :=
  @joinLow rowCost 1152 0 1600 64 442343842752 10281942168 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial46
