import OppermannP2.HalfGreavesInitial42Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 14238175667 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 354673952348 :=
  @joinLow rowCost 1152 0 1024 64 340435776681 14238175667 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 13776987236 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 368450939584 :=
  @joinLow rowCost 1152 0 1088 64 354673952348 13776987236 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 13371265837 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 381822205421 :=
  @joinLow rowCost 1152 0 1152 64 368450939584 13371265837 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12928465460 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 394750670881 :=
  @joinLow rowCost 1152 0 1216 64 381822205421 12928465460 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial42
