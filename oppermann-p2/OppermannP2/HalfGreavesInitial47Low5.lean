import OppermannP2.HalfGreavesInitial47Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11794271385 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 396298439151 :=
  @joinLow rowCost 1152 0 1280 64 384504167766 11794271385 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11430314637 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 407728753788 :=
  @joinLow rowCost 1152 0 1344 64 396298439151 11430314637 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 11105738094 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 418834491882 :=
  @joinLow rowCost 1152 0 1408 64 407728753788 11105738094 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10783532900 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 429618024782 :=
  @joinLow rowCost 1152 0 1472 64 418834491882 10783532900 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial47
