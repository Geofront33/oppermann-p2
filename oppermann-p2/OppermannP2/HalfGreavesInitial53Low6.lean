import OppermannP2.HalfGreavesInitial53Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9823582105 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 432673058207 :=
  @joinLow rowCost 1152 0 1536 64 422849476102 9823582105 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9562417982 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 442235476189 :=
  @joinLow rowCost 1152 0 1600 64 432673058207 9562417982 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial53
