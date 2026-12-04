import OppermannP2.HalfGreavesMixedRow39Low3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7651918284 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 214290597440 :=
  @joinLow rowCost 1536 0 1024 64 206638679156 7651918284 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7307981116 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 221598578556 :=
  @joinLow rowCost 1536 0 1088 64 214290597440 7307981116 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7000187155 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 228598765711 :=
  @joinLow rowCost 1536 0 1152 64 221598578556 7000187155 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6720951879 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 235319717590 :=
  @joinLow rowCost 1536 0 1216 64 228598765711 6720951879 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
