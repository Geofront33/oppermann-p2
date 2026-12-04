import OppermannP2.HalfGreavesTwelfthLow3

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8874236407 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 218965514208 :=
  @joinLow rowCost 1536 0 1024 64 210091277801 8874236407 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8601383667 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 227566897875 :=
  @joinLow rowCost 1536 0 1088 64 218965514208 8601383667 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8352165548 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 235919063423 :=
  @joinLow rowCost 1536 0 1152 64 227566897875 8352165548 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8119877731 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 244038941154 :=
  @joinLow rowCost 1536 0 1216 64 235919063423 8119877731 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Twelfth
