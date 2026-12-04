import OppermannP2.HalfGreavesInitial41Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 14448951971 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 356924902950 :=
  @joinLow rowCost 1152 0 1024 64 342475950979 14448951971 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 13966815858 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 370891718808 :=
  @joinLow rowCost 1152 0 1088 64 356924902950 13966815858 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 13509665476 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 384401384284 :=
  @joinLow rowCost 1152 0 1152 64 370891718808 13509665476 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 13063612557 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 397464996841 :=
  @joinLow rowCost 1152 0 1216 64 384401384284 13063612557 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial41
