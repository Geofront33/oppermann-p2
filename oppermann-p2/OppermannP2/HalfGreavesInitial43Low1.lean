import OppermannP2.HalfGreavesInitial43Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23695288940 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 142246784807 :=
  @joinLow rowCost 1152 0 256 64 118551495867 23695288940 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22148420321 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 164395205128 :=
  @joinLow rowCost 1152 0 320 64 142246784807 22148420321 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20860346112 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185255551240 :=
  @joinLow rowCost 1152 0 384 64 164395205128 20860346112 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20039766116 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 205295317356 :=
  @joinLow rowCost 1152 0 448 64 185255551240 20039766116 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial43
