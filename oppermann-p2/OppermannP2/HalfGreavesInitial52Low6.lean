import OppermannP2.HalfGreavesInitial52Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9943061908 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 433152971088 :=
  @joinLow rowCost 1152 0 1536 64 423209909180 9943061908 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9671020238 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 442823991326 :=
  @joinLow rowCost 1152 0 1600 64 433152971088 9671020238 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial52
