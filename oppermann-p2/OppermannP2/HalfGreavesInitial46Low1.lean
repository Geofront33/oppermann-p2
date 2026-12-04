import OppermannP2.HalfGreavesInitial46Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23566064381 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 143787033564 :=
  @joinLow rowCost 1152 0 256 64 120220969183 23566064381 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22006833609 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 165793867173 :=
  @joinLow rowCost 1152 0 320 64 143787033564 22006833609 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20703156114 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 186497023287 :=
  @joinLow rowCost 1152 0 384 64 165793867173 20703156114 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19861460213 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 206358483500 :=
  @joinLow rowCost 1152 0 448 64 186497023287 19861460213 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial46
