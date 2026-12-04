import OppermannP2.HalfGreavesInitial41Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 12644620223 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 410109617064 :=
  @joinLow rowCost 1152 0 1280 64 397464996841 12644620223 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 12276823789 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 422386440853 :=
  @joinLow rowCost 1152 0 1344 64 410109617064 12276823789 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 11933437322 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 434319878175 :=
  @joinLow rowCost 1152 0 1408 64 422386440853 11933437322 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 11578386302 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 445898264477 :=
  @joinLow rowCost 1152 0 1472 64 434319878175 11578386302 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial41
