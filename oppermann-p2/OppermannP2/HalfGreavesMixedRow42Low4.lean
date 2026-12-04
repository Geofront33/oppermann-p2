import OppermannP2.HalfGreavesMixedRow42Low3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7658589835 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 215180914583 :=
  @joinLow rowCost 1536 0 1024 64 207522324748 7658589835 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7307671276 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 222488585859 :=
  @joinLow rowCost 1536 0 1088 64 215180914583 7307671276 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6992676662 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 229481262521 :=
  @joinLow rowCost 1536 0 1152 64 222488585859 6992676662 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6705989295 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 236187251816 :=
  @joinLow rowCost 1536 0 1216 64 229481262521 6705989295 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
