import OppermannP2.HalfGreavesSixteenthLow3

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8446956673 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 217654793322 :=
  @joinLow rowCost 1536 0 1024 64 209207836649 8446956673 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8196395512 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 225851188834 :=
  @joinLow rowCost 1536 0 1088 64 217654793322 8196395512 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7967826640 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 233819015474 :=
  @joinLow rowCost 1536 0 1152 64 225851188834 7967826640 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7754884802 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 241573900276 :=
  @joinLow rowCost 1536 0 1216 64 233819015474 7754884802 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Sixteenth
