import OppermannP2.HalfGreavesInitial52Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23743410662 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 147395587317 :=
  @joinLow rowCost 1152 0 256 64 123652176655 23743410662 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22170238841 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 169565826158 :=
  @joinLow rowCost 1152 0 320 64 147395587317 22170238841 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20851970272 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 190417796430 :=
  @joinLow rowCost 1152 0 384 64 169565826158 20851970272 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19995983614 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 210413780044 :=
  @joinLow rowCost 1152 0 448 64 190417796430 19995983614 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial52
