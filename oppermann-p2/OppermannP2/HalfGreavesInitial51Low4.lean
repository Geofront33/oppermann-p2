import OppermannP2.HalfGreavesInitial51Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 12812041313 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 344750522929 :=
  @joinLow rowCost 1152 0 1024 64 331938481616 12812041313 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12380811786 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 357131334715 :=
  @joinLow rowCost 1152 0 1088 64 344750522929 12380811786 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 11996222388 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 369127557103 :=
  @joinLow rowCost 1152 0 1152 64 357131334715 11996222388 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 11610796256 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 380738353359 :=
  @joinLow rowCost 1152 0 1216 64 369127557103 11610796256 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial51
