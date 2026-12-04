import OppermannP2.HalfGreavesInitial39Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 24418585980 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 141353603430 :=
  @joinLow rowCost 1152 0 256 64 116935017450 24418585980 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22916698979 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 164270302409 :=
  @joinLow rowCost 1152 0 320 64 141353603430 22916698979 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21687067719 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185957370128 :=
  @joinLow rowCost 1152 0 384 64 164270302409 21687067719 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20946577547 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 206903947675 :=
  @joinLow rowCost 1152 0 448 64 185957370128 20946577547 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial39
