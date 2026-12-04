import OppermannP2.HalfGreavesInitial53Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23800717925 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 147986639171 :=
  @joinLow rowCost 1152 0 256 64 124185921246 23800717925 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22226047298 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 170212686469 :=
  @joinLow rowCost 1152 0 320 64 147986639171 22226047298 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20906336033 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 191119022502 :=
  @joinLow rowCost 1152 0 384 64 170212686469 20906336033 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20049645580 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 211168668082 :=
  @joinLow rowCost 1152 0 448 64 191119022502 20049645580 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial53
