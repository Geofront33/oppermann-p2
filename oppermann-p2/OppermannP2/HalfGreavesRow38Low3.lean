import OppermannP2.HalfGreavesRow38Low2

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9332562452 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 181082271804 :=
  @joinLow rowCost 1536 0 768 64 171749709352 9332562452 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8850757697 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 189933029501 :=
  @joinLow rowCost 1536 0 832 64 181082271804 8850757697 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8400378158 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 198333407659 :=
  @joinLow rowCost 1536 0 896 64 189933029501 8400378158 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8006392013 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 206339799672 :=
  @joinLow rowCost 1536 0 960 64 198333407659 8006392013 throughLow960 low960

end OppermannP2.HalfGreaves.MixedPhysical.Row38
