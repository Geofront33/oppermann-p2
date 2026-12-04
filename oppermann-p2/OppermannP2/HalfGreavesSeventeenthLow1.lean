import OppermannP2.HalfGreavesSeventeenthLow0

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14740675682 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88837754836 :=
  @joinLow rowCost 1536 0 256 64 74097079154 14740675682 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14012353810 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102850108646 :=
  @joinLow rowCost 1536 0 320 64 88837754836 14012353810 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13587968565 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116438077211 :=
  @joinLow rowCost 1536 0 384 64 102850108646 13587968565 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 13020379345 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129458456556 :=
  @joinLow rowCost 1536 0 448 64 116438077211 13020379345 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Seventeenth
