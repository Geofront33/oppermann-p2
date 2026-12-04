import OppermannP2.HalfGreavesInitial48Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11656420150 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 394764471290 :=
  @joinLow rowCost 1152 0 1280 64 383108051140 11656420150 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11326109016 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 406090580306 :=
  @joinLow rowCost 1152 0 1344 64 394764471290 11326109016 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10992399337 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 417082979643 :=
  @joinLow rowCost 1152 0 1408 64 406090580306 10992399337 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10652235630 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 427735215273 :=
  @joinLow rowCost 1152 0 1472 64 417082979643 10652235630 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial48
