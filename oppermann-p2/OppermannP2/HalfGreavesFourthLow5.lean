import OppermannP2.HalfGreavesFourthLow4

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 10390498193 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 387523252091 :=
  @joinLow rowCost 1152 0 1280 64 377132753898 10390498193 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 10102720554 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 397625972645 :=
  @joinLow rowCost 1152 0 1344 64 387523252091 10102720554 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 9834394697 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 407460367342 :=
  @joinLow rowCost 1152 0 1408 64 397625972645 9834394697 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 9546222515 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 417006589857 :=
  @joinLow rowCost 1152 0 1472 64 407460367342 9546222515 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Fourth
