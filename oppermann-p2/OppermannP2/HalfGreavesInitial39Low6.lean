import OppermannP2.HalfGreavesInitial39Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 11554739507 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 465830154450 :=
  @joinLow rowCost 1152 0 1536 64 454275414943 11554739507 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 11220553959 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 477050708409 :=
  @joinLow rowCost 1152 0 1600 64 465830154450 11220553959 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial39
