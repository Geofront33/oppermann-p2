import OppermannP2.HalfGreavesInitial54Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23861880523 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 148566156569 :=
  @joinLow rowCost 1152 0 256 64 124704276046 23861880523 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22285837700 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 170851994269 :=
  @joinLow rowCost 1152 0 320 64 148566156569 22285837700 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20964929178 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 191816923447 :=
  @joinLow rowCost 1152 0 384 64 170851994269 20964929178 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20107845941 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 211924769388 :=
  @joinLow rowCost 1152 0 448 64 191816923447 20107845941 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial54
