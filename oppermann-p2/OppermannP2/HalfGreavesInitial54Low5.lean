import OppermannP2.HalfGreavesInitial54Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 10989570262 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 391812109786 :=
  @joinLow rowCost 1152 0 1280 64 380822539524 10989570262 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 10640483683 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 402452593469 :=
  @joinLow rowCost 1152 0 1344 64 391812109786 10640483683 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10321605510 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 412774198979 :=
  @joinLow rowCost 1152 0 1408 64 402452593469 10321605510 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10000579536 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 422774778515 :=
  @joinLow rowCost 1152 0 1472 64 412774198979 10000579536 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial54
