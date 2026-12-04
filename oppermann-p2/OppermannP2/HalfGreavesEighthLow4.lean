import OppermannP2.HalfGreavesEighthLow3

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 9373291853 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 223613426916 :=
  @joinLow rowCost 1536 0 1024 64 214240135063 9373291853 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 9072633539 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 232686060455 :=
  @joinLow rowCost 1536 0 1088 64 223613426916 9072633539 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8797587479 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 241483647934 :=
  @joinLow rowCost 1536 0 1152 64 232686060455 8797587479 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8541039044 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 250024686978 :=
  @joinLow rowCost 1536 0 1216 64 241483647934 8541039044 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Eighth
