import OppermannP2.HalfGreavesInitial47Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23565639080 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 144369481603 :=
  @joinLow rowCost 1152 0 256 64 120803842523 23565639080 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22003365967 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 166372847570 :=
  @joinLow rowCost 1152 0 320 64 144369481603 22003365967 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20696333140 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 187069180710 :=
  @joinLow rowCost 1152 0 384 64 166372847570 20696333140 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19850619999 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 206919800709 :=
  @joinLow rowCost 1152 0 448 64 187069180710 19850619999 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial47
