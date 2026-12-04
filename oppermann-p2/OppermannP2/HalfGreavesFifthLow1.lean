import OppermannP2.HalfGreavesFifthLow0

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 24194452291 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 151260264299 :=
  @joinLow rowCost 1152 0 256 64 127065812008 24194452291 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22613990525 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 173874254824 :=
  @joinLow rowCost 1152 0 320 64 151260264299 22613990525 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21289493891 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 195163748715 :=
  @joinLow rowCost 1152 0 384 64 173874254824 21289493891 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20433815473 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 215597564188 :=
  @joinLow rowCost 1152 0 448 64 195163748715 20433815473 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Fifth
