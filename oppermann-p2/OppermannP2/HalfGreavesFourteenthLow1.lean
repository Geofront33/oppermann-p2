import OppermannP2.HalfGreavesFourteenthLow0

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14656605824 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88070631174 :=
  @joinLow rowCost 1536 0 256 64 73414025350 14656605824 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13929885388 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102000516562 :=
  @joinLow rowCost 1536 0 320 64 88070631174 13929885388 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13505731910 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115506248472 :=
  @joinLow rowCost 1536 0 384 64 102000516562 13505731910 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12939607031 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128445855503 :=
  @joinLow rowCost 1536 0 448 64 115506248472 12939607031 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Fourteenth
