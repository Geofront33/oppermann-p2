import OppermannP2.HalfGreavesFourthLow5

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9307330843 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 426313920700 :=
  @joinLow rowCost 1152 0 1536 64 417006589857 9307330843 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9064417074 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 435378337774 :=
  @joinLow rowCost 1152 0 1600 64 426313920700 9064417074 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Fourth
