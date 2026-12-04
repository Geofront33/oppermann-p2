import OppermannP2.HalfGreavesInitial52Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11143854694 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 391690207327 :=
  @joinLow rowCost 1152 0 1280 64 380546352633 11143854694 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 10809596107 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 402499803434 :=
  @joinLow rowCost 1152 0 1344 64 391690207327 10809596107 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10506771668 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 413006575102 :=
  @joinLow rowCost 1152 0 1408 64 402499803434 10506771668 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10203334078 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 423209909180 :=
  @joinLow rowCost 1152 0 1472 64 413006575102 10203334078 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial52
