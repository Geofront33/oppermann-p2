import OppermannP2.HalfGreavesMixedRow41Low2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9364012319 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 181917980988 :=
  @joinLow rowCost 1536 0 768 64 172553968669 9364012319 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8875778442 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 190793759430 :=
  @joinLow rowCost 1536 0 832 64 181917980988 8875778442 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8418698678 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 199212458108 :=
  @joinLow rowCost 1536 0 896 64 190793759430 8418698678 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8017822351 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 207230280459 :=
  @joinLow rowCost 1536 0 960 64 199212458108 8017822351 throughLow960 low960

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
