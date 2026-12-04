import OppermannP2.HalfGreavesInitial51Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10037136500 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 433928337590 :=
  @joinLow rowCost 1152 0 1536 64 423891201090 10037136500 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9761056283 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 443689393873 :=
  @joinLow rowCost 1152 0 1600 64 433928337590 9761056283 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial51
