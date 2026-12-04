import OppermannP2.HalfGreavesThirdLow5

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9433715656 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 429354051536 :=
  @joinLow rowCost 1152 0 1536 64 419920335880 9433715656 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9171480848 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 438525532384 :=
  @joinLow rowCost 1152 0 1600 64 429354051536 9171480848 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Third
