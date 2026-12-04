import OppermannP2.HalfGreavesMixedRow48Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow48

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9413440984 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 183100660973 :=
  @joinLow rowCost 1536 0 768 64 173687219989 9413440984 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8917140761 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 192017801734 :=
  @joinLow rowCost 1536 0 832 64 183100660973 8917140761 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8451534014 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200469335748 :=
  @joinLow rowCost 1536 0 896 64 192017801734 8451534014 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8041820690 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208511156438 :=
  @joinLow rowCost 1536 0 960 64 200469335748 8041820690 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7670408138 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 216181564576 :=
  @joinLow rowCost 1536 0 1024 64 208511156438 7670408138 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7312054109 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223493618685 :=
  @joinLow rowCost 1536 0 1088 64 216181564576 7312054109 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6989352296 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230482970981 :=
  @joinLow rowCost 1536 0 1152 64 223493618685 6989352296 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6694665017 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 237177635998 :=
  @joinLow rowCost 1536 0 1216 64 230482970981 6694665017 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow48
