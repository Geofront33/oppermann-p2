import OppermannP2.HalfGreavesMixedRow43Low3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7662178630 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 215473673842 :=
  @joinLow rowCost 1536 0 1024 64 207811495212 7662178630 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7309184623 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 222782858465 :=
  @joinLow rowCost 1536 0 1088 64 215473673842 7309184623 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6992051012 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 229774909477 :=
  @joinLow rowCost 1536 0 1152 64 222782858465 6992051012 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6703153974 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 236478063451 :=
  @joinLow rowCost 1536 0 1216 64 229774909477 6703153974 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
