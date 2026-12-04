import OppermannP2.HalfGreavesSixthLow4

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 10160996925 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 387308988820 :=
  @joinLow rowCost 1152 0 1280 64 377147991895 10160996925 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 9880930304 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 397189919124 :=
  @joinLow rowCost 1152 0 1344 64 387308988820 9880930304 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 9610802674 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 406800721798 :=
  @joinLow rowCost 1152 0 1408 64 397189919124 9610802674 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 9335570455 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 416136292253 :=
  @joinLow rowCost 1152 0 1472 64 406800721798 9335570455 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Sixth
