import OppermannP2.HalfGreavesInitial41Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 19512449617 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224977818246 :=
  @joinLow rowCost 1152 0 512 64 205465368629 19512449617 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 18994697589 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 243972515835 :=
  @joinLow rowCost 1152 0 576 64 224977818246 18994697589 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 18012730285 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 261985246120 :=
  @joinLow rowCost 1152 0 640 64 243972515835 18012730285 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 17194828796 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 279180074916 :=
  @joinLow rowCost 1152 0 704 64 261985246120 17194828796 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial41
