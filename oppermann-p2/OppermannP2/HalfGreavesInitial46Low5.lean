import OppermannP2.HalfGreavesInitial46Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11917800421 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 398058580754 :=
  @joinLow rowCost 1152 0 1280 64 386140780333 11917800421 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11572504499 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 409631085253 :=
  @joinLow rowCost 1152 0 1344 64 398058580754 11572504499 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 11250999625 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 420882084878 :=
  @joinLow rowCost 1152 0 1408 64 409631085253 11250999625 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10889407060 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 431771491938 :=
  @joinLow rowCost 1152 0 1472 64 420882084878 10889407060 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial46
