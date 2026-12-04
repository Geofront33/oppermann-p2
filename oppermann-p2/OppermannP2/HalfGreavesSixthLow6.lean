import OppermannP2.HalfGreavesSixthLow5

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9108359808 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 425244652061 :=
  @joinLow rowCost 1152 0 1536 64 416136292253 9108359808 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 8876708193 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 434121360254 :=
  @joinLow rowCost 1152 0 1600 64 425244652061 8876708193 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Sixth
