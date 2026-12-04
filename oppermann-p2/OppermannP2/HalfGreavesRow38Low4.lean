import OppermannP2.HalfGreavesRow38Low3

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7651339445 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 213991139117 :=
  @joinLow rowCost 1536 0 1024 64 206339799672 7651339445 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7310011375 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 221301150492 :=
  @joinLow rowCost 1536 0 1088 64 213991139117 7310011375 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7004915199 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 228306065691 :=
  @joinLow rowCost 1536 0 1152 64 221301150492 7004915199 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6728477747 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 235034543438 :=
  @joinLow rowCost 1536 0 1216 64 228306065691 6728477747 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedPhysical.Row38
