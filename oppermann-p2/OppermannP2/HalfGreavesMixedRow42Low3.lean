import OppermannP2.HalfGreavesMixedRow42Low2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9375003425 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182188742665 :=
  @joinLow rowCost 1536 0 768 64 172813739240 9375003425 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8884874630 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191073617295 :=
  @joinLow rowCost 1536 0 832 64 182188742665 8884874630 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8425811843 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 199499429138 :=
  @joinLow rowCost 1536 0 896 64 191073617295 8425811843 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8022895610 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 207522324748 :=
  @joinLow rowCost 1536 0 960 64 199499429138 8022895610 throughLow960 low960

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
