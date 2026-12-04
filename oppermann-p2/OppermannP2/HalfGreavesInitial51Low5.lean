import OppermannP2.HalfGreavesInitial51Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11257664699 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 391996018058 :=
  @joinLow rowCost 1152 0 1280 64 380738353359 11257664699 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 10932934201 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 402928952259 :=
  @joinLow rowCost 1152 0 1344 64 391996018058 10932934201 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10641270284 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 413570222543 :=
  @joinLow rowCost 1152 0 1408 64 402928952259 10641270284 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10320978547 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 423891201090 :=
  @joinLow rowCost 1152 0 1472 64 413570222543 10320978547 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial51
