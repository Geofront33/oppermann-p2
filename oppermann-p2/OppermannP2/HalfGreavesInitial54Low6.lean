import OppermannP2.HalfGreavesInitial54Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 9731336332 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 432506114847 :=
  @joinLow rowCost 1152 0 1536 64 422774778515 9731336332 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9461402447 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 441967517294 :=
  @joinLow rowCost 1152 0 1600 64 432506114847 9461402447 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial54
