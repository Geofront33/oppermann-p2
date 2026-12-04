import OppermannP2.HalfGreavesTwelfthLow0

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14609901397 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87554164629 :=
  @joinLow rowCost 1536 0 256 64 72944263232 14609901397 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13884584004 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101438748633 :=
  @joinLow rowCost 1536 0 320 64 87554164629 13884584004 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13461144031 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114899892664 :=
  @joinLow rowCost 1536 0 384 64 101438748633 13461144031 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12896456194 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127796348858 :=
  @joinLow rowCost 1536 0 448 64 114899892664 12896456194 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Twelfth
