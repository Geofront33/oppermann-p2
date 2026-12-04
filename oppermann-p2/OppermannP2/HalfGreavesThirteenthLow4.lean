import OppermannP2.HalfGreavesThirteenthLow3

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8841844075 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 219045685204 :=
  @joinLow rowCost 1536 0 1024 64 210203841129 8841844075 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8567075009 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 227612760213 :=
  @joinLow rowCost 1536 0 1088 64 219045685204 8567075009 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8315764526 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 235928524739 :=
  @joinLow rowCost 1536 0 1152 64 227612760213 8315764526 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8081192266 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 244009717005 :=
  @joinLow rowCost 1536 0 1216 64 235928524739 8081192266 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Thirteenth
