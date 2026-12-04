import OppermannP2.HalfGreavesThirteenthLow0

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14632044021 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87812155933 :=
  @joinLow rowCost 1536 0 256 64 73180111912 14632044021 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13905986825 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101718142758 :=
  @joinLow rowCost 1536 0 320 64 87812155933 13905986825 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13482123100 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 115200265858 :=
  @joinLow rowCost 1536 0 384 64 101718142758 13482123100 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12916661697 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128116927555 :=
  @joinLow rowCost 1536 0 448 64 115200265858 12916661697 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Thirteenth
