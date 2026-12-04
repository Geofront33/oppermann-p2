import OppermannP2.HalfGreavesRow37Low2

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9322782616 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 180796370908 :=
  @joinLow rowCost 1536 0 768 64 171473588292 9322782616 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8843395093 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 189639766001 :=
  @joinLow rowCost 1536 0 832 64 180796370908 8843395093 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8395526164 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 198035292165 :=
  @joinLow rowCost 1536 0 896 64 189639766001 8395526164 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8004122555 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 206039414720 :=
  @joinLow rowCost 1536 0 960 64 198035292165 8004122555 throughLow960 low960

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
