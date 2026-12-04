import OppermannP2.HalfGreavesMixedRow50Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow50

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9425030900 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 183353314879 :=
  @joinLow rowCost 1536 0 768 64 173928283979 9425030900 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8927337496 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 192280652375 :=
  @joinLow rowCost 1536 0 832 64 183353314879 8927337496 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8460253360 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200740905735 :=
  @joinLow rowCost 1536 0 896 64 192280652375 8460253360 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8049016509 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208789922244 :=
  @joinLow rowCost 1536 0 960 64 200740905735 8049016509 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7676018404 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 216465940648 :=
  @joinLow rowCost 1536 0 1024 64 208789922244 7676018404 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7316004615 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223781945263 :=
  @joinLow rowCost 1536 0 1088 64 216465940648 7316004615 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6991592225 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230773537488 :=
  @joinLow rowCost 1536 0 1152 64 223781945263 6991592225 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6695138352 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 237468675840 :=
  @joinLow rowCost 1536 0 1216 64 230773537488 6695138352 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow50
