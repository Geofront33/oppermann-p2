import OppermannP2.HalfGreavesNinthLow3

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 9146258638 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 221066760434 :=
  @joinLow rowCost 1536 0 1024 64 211920501796 9146258638 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8862841671 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 229929602105 :=
  @joinLow rowCost 1536 0 1088 64 221066760434 8862841671 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8604187283 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 238533789388 :=
  @joinLow rowCost 1536 0 1152 64 229929602105 8604187283 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8363413919 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 246897203307 :=
  @joinLow rowCost 1536 0 1216 64 238533789388 8363413919 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Ninth
