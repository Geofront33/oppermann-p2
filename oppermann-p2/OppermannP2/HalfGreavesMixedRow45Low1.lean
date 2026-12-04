import OppermannP2.HalfGreavesMixedRow45Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow45

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9396094761 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182713700985 :=
  @joinLow rowCost 1536 0 768 64 173317606224 9396094761 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8902054983 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191615755968 :=
  @joinLow rowCost 1536 0 832 64 182713700985 8902054983 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8438835519 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200054591487 :=
  @joinLow rowCost 1536 0 896 64 191615755968 8438835519 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8031580923 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208086172410 :=
  @joinLow rowCost 1536 0 960 64 200054591487 8031580923 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7662723343 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 215748895753 :=
  @joinLow rowCost 1536 0 1024 64 208086172410 7662723343 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7307036930 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223055932683 :=
  @joinLow rowCost 1536 0 1088 64 215748895753 7307036930 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6987083130 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230043015813 :=
  @joinLow rowCost 1536 0 1152 64 223055932683 6987083130 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6695232665 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 236738248478 :=
  @joinLow rowCost 1536 0 1216 64 230043015813 6695232665 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow45
