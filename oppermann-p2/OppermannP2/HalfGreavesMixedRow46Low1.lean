import OppermannP2.HalfGreavesMixedRow46Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow46

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9401866522 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182843752549 :=
  @joinLow rowCost 1536 0 768 64 173441886027 9401866522 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8907049719 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191750802268 :=
  @joinLow rowCost 1536 0 832 64 182843752549 8907049719 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8443010817 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200193813085 :=
  @joinLow rowCost 1536 0 896 64 191750802268 8443010817 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8034912668 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208228725753 :=
  @joinLow rowCost 1536 0 960 64 200193813085 8034912668 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7665178987 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 215893904740 :=
  @joinLow rowCost 1536 0 1024 64 208228725753 7665178987 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7308578709 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223202483449 :=
  @joinLow rowCost 1536 0 1088 64 215893904740 7308578709 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6987683630 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230190167079 :=
  @joinLow rowCost 1536 0 1152 64 223202483449 6987683630 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6694861638 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 236885028717 :=
  @joinLow rowCost 1536 0 1216 64 230190167079 6694861638 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow46
