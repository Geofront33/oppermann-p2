import OppermannP2.HalfGreavesMixedRow43Low2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9386164583 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182455440414 :=
  @joinLow rowCost 1536 0 768 64 173069275831 9386164583 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8894253419 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191349693833 :=
  @joinLow rowCost 1536 0 832 64 182455440414 8894253419 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8433320845 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 199783014678 :=
  @joinLow rowCost 1536 0 896 64 191349693833 8433320845 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8028480534 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 207811495212 :=
  @joinLow rowCost 1536 0 960 64 199783014678 8028480534 throughLow960 low960

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
