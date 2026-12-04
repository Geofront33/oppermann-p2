import OppermannP2.HalfGreavesInitial44Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 12188470392 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 402254718177 :=
  @joinLow rowCost 1152 0 1280 64 390066247785 12188470392 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11826164992 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 414080883169 :=
  @joinLow rowCost 1152 0 1344 64 402254718177 11826164992 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 11500910481 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 425581793650 :=
  @joinLow rowCost 1152 0 1408 64 414080883169 11500910481 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 11143743520 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 436725537170 :=
  @joinLow rowCost 1152 0 1472 64 425581793650 11143743520 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial44
