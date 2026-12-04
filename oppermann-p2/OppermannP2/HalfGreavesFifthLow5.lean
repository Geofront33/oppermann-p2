import OppermannP2.HalfGreavesFifthLow4

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 10276775671 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 387494665616 :=
  @joinLow rowCost 1152 0 1280 64 377217889945 10276775671 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 9983313923 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 397477979539 :=
  @joinLow rowCost 1152 0 1344 64 387494665616 9983313923 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 9716533264 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 407194512803 :=
  @joinLow rowCost 1152 0 1408 64 397477979539 9716533264 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 9446902040 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 416641414843 :=
  @joinLow rowCost 1152 0 1472 64 407194512803 9446902040 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Fifth
