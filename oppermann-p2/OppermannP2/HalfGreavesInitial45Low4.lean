import OppermannP2.HalfGreavesInitial45Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 13735948815 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 349395798170 :=
  @joinLow rowCost 1152 0 1024 64 335659849355 13735948815 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 13275511958 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 362671310128 :=
  @joinLow rowCost 1152 0 1088 64 349395798170 13275511958 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 12872710246 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 375544020374 :=
  @joinLow rowCost 1152 0 1152 64 362671310128 12872710246 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12472677147 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 388016697521 :=
  @joinLow rowCost 1152 0 1216 64 375544020374 12472677147 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial45
