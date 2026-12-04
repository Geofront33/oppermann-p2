import OppermannP2.HalfGreavesInitial44Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10800583583 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 447526120753 :=
  @joinLow rowCost 1152 0 1536 64 436725537170 10800583583 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10493146066 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 458019266819 :=
  @joinLow rowCost 1152 0 1600 64 447526120753 10493146066 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial44
