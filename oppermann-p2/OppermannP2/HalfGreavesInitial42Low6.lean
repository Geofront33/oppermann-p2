import OppermannP2.HalfGreavesInitial42Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 11092003823 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 453581315195 :=
  @joinLow rowCost 1152 0 1536 64 442489311372 11092003823 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10789628740 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 464370943935 :=
  @joinLow rowCost 1152 0 1600 64 453581315195 10789628740 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial42
