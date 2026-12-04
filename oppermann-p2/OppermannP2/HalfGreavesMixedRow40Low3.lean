import OppermannP2.HalfGreavesMixedRow40Low2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9353238947 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 181643236870 :=
  @joinLow rowCost 1536 0 768 64 172289997923 9353238947 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8867019147 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 190510256017 :=
  @joinLow rowCost 1536 0 832 64 181643236870 8867019147 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8412042603 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 198922298620 :=
  @joinLow rowCost 1536 0 896 64 190510256017 8412042603 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8013329238 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 206935627858 :=
  @joinLow rowCost 1536 0 960 64 198922298620 8013329238 throughLow960 low960

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
