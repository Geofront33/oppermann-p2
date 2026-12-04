import OppermannP2.HalfGreavesInitial49Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 13065429844 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 345185475750 :=
  @joinLow rowCost 1152 0 1024 64 332120045906 13065429844 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12653700319 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 357839176069 :=
  @joinLow rowCost 1152 0 1088 64 345185475750 12653700319 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 12291503971 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 370130680040 :=
  @joinLow rowCost 1152 0 1152 64 357839176069 12291503971 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 11896196768 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 382026876808 :=
  @joinLow rowCost 1152 0 1216 64 370130680040 11896196768 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial49
