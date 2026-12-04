import OppermannP2.HalfGreavesMixedRow49Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9419235833 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 183227518898 :=
  @joinLow rowCost 1536 0 768 64 173808283065 9419235833 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8922228062 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 192149746960 :=
  @joinLow rowCost 1536 0 832 64 183227518898 8922228062 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8455871594 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200605618554 :=
  @joinLow rowCost 1536 0 896 64 192149746960 8455871594 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8045385355 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208651003909 :=
  @joinLow rowCost 1536 0 960 64 200605618554 8045385355 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7673168694 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 216324172603 :=
  @joinLow rowCost 1536 0 1024 64 208651003909 7673168694 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7313973368 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223638145971 :=
  @joinLow rowCost 1536 0 1088 64 216324172603 7313973368 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6990404608 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230628550579 :=
  @joinLow rowCost 1536 0 1152 64 223638145971 6990404608 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6694822047 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 237323372626 :=
  @joinLow rowCost 1536 0 1216 64 230628550579 6694822047 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
