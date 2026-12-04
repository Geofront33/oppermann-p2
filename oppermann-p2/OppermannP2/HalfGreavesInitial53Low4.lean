import OppermannP2.HalfGreavesInitial53Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 12659489472 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 345138734908 :=
  @joinLow rowCost 1152 0 1024 64 332479245436 12659489472 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12216243079 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 357354977987 :=
  @joinLow rowCost 1152 0 1088 64 345138734908 12216243079 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 11817674283 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 369172652270 :=
  @joinLow rowCost 1152 0 1152 64 357354977987 11817674283 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 11416412887 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 380589065157 :=
  @joinLow rowCost 1152 0 1216 64 369172652270 11416412887 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial53
