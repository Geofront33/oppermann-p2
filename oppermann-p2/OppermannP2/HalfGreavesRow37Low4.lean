import OppermannP2.HalfGreavesRow37Low3

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7651745423 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 213691160143 :=
  @joinLow rowCost 1536 0 1024 64 206039414720 7651745423 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7313187076 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 221004347219 :=
  @joinLow rowCost 1536 0 1088 64 213691160143 7313187076 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7010958662 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 228015305881 :=
  @joinLow rowCost 1536 0 1152 64 221004347219 7010958662 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6737496281 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 234752802162 :=
  @joinLow rowCost 1536 0 1216 64 228015305881 6737496281 throughLow1216 low1216

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
