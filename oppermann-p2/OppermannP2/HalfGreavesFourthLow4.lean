import OppermannP2.HalfGreavesFourthLow3

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 11743173109 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 344035835944 :=
  @joinLow rowCost 1152 0 1024 64 332292662835 11743173109 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 11368316073 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 355404152017 :=
  @joinLow rowCost 1152 0 1088 64 344035835944 11368316073 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 11033673436 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 366437825453 :=
  @joinLow rowCost 1152 0 1152 64 355404152017 11033673436 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 10694928445 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 377132753898 :=
  @joinLow rowCost 1152 0 1216 64 366437825453 10694928445 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Fourth
