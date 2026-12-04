import OppermannP2.HalfGreavesInitial49Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11520106111 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 393546982919 :=
  @joinLow rowCost 1152 0 1280 64 382026876808 11520106111 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11177235521 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 404724218440 :=
  @joinLow rowCost 1152 0 1344 64 393546982919 11177235521 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10870637051 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 415594855491 :=
  @joinLow rowCost 1152 0 1408 64 404724218440 10870637051 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10559963718 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 426154819209 :=
  @joinLow rowCost 1152 0 1472 64 415594855491 10559963718 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial49
