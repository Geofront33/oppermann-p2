import OppermannP2.HalfGreavesThirdLow4

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 10637904531 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 389929999942 :=
  @joinLow rowCost 1152 0 1280 64 379292095411 10637904531 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 10303919608 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 400233919550 :=
  @joinLow rowCost 1152 0 1344 64 389929999942 10303919608 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 9997748315 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 410231667865 :=
  @joinLow rowCost 1152 0 1408 64 400233919550 9997748315 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 9688668015 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 419920335880 :=
  @joinLow rowCost 1152 0 1472 64 410231667865 9688668015 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Third
