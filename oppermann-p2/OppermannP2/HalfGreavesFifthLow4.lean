import OppermannP2.HalfGreavesFifthLow3

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 11642466516 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 344446912554 :=
  @joinLow rowCost 1152 0 1024 64 332804446038 11642466516 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 11264121984 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 355711034538 :=
  @joinLow rowCost 1152 0 1088 64 344446912554 11264121984 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 10925085240 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 366636119778 :=
  @joinLow rowCost 1152 0 1152 64 355711034538 10925085240 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 10581770167 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 377217889945 :=
  @joinLow rowCost 1152 0 1216 64 366636119778 10581770167 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Fifth
