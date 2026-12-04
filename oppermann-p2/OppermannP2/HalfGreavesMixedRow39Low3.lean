import OppermannP2.HalfGreavesMixedRow39Low2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9342736175 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 181364619900 :=
  @joinLow rowCost 1536 0 768 64 172021883725 9342736175 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8858656817 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 190223276717 :=
  @joinLow rowCost 1536 0 832 64 181364619900 8858656817 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8405910976 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 198629187693 :=
  @joinLow rowCost 1536 0 896 64 190223276717 8405910976 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8009491463 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 206638679156 :=
  @joinLow rowCost 1536 0 960 64 198629187693 8009491463 throughLow960 low960

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
