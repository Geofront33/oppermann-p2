import OppermannP2.HalfGreavesInitial45Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23585017829 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 143230853894 :=
  @joinLow rowCost 1152 0 256 64 119645836065 23585017829 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22029231613 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 165260085507 :=
  @joinLow rowCost 1152 0 320 64 143230853894 22029231613 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20729569974 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185989655481 :=
  @joinLow rowCost 1152 0 384 64 165260085507 20729569974 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19892594517 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 205882249998 :=
  @joinLow rowCost 1152 0 448 64 185989655481 19892594517 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial45
