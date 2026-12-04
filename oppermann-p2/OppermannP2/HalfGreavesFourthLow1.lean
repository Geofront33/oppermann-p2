import OppermannP2.HalfGreavesFourthLow0

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 24126777940 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 150750019498 :=
  @joinLow rowCost 1152 0 256 64 126623241558 24126777940 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22547127050 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 173297146548 :=
  @joinLow rowCost 1152 0 320 64 150750019498 22547127050 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21223195290 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 194520341838 :=
  @joinLow rowCost 1152 0 384 64 173297146548 21223195290 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20366683352 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 214887025190 :=
  @joinLow rowCost 1152 0 448 64 194520341838 20366683352 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Fourth
