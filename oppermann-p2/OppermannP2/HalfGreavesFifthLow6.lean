import OppermannP2.HalfGreavesFifthLow5

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9216957448 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 425858372291 :=
  @joinLow rowCost 1152 0 1536 64 416641414843 9216957448 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 8969709549 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 434828081840 :=
  @joinLow rowCost 1152 0 1600 64 425858372291 8969709549 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Fifth
