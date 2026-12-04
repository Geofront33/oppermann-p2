import OppermannP2.HalfGreavesMixedRow41Low3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7655631543 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 214885912002 :=
  @joinLow rowCost 1536 0 1024 64 207230280459 7655631543 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7306908748 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 222192820750 :=
  @joinLow rowCost 1536 0 1088 64 214885912002 7306908748 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6994177497 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 229186998247 :=
  @joinLow rowCost 1536 0 1152 64 222192820750 6994177497 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6709829314 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 235896827561 :=
  @joinLow rowCost 1536 0 1216 64 229186998247 6709829314 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
