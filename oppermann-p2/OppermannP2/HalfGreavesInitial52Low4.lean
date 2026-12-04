import OppermannP2.HalfGreavesInitial52Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 12725459571 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 344862798623 :=
  @joinLow rowCost 1152 0 1024 64 332137339052 12725459571 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12287419584 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 357150218207 :=
  @joinLow rowCost 1152 0 1088 64 344862798623 12287419584 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 11895312975 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 369045531182 :=
  @joinLow rowCost 1152 0 1152 64 357150218207 11895312975 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 11500821451 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 380546352633 :=
  @joinLow rowCost 1152 0 1216 64 369045531182 11500821451 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial52
