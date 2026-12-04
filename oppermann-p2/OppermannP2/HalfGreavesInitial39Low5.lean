import OppermannP2.HalfGreavesInitial39Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 13041595464 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 417432484971 :=
  @joinLow rowCost 1152 0 1280 64 404390889507 13041595464 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 12651276900 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 430083761871 :=
  @joinLow rowCost 1152 0 1344 64 417432484971 12651276900 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 12285581753 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 442369343624 :=
  @joinLow rowCost 1152 0 1408 64 430083761871 12285581753 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 11906071319 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 454275414943 :=
  @joinLow rowCost 1152 0 1472 64 442369343624 11906071319 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial39
