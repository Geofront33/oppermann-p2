import OppermannP2.HalfGreavesInitial47Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 13392338877 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 346776767543 :=
  @joinLow rowCost 1152 0 1024 64 333384428666 13392338877 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12958055831 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 359734823374 :=
  @joinLow rowCost 1152 0 1088 64 346776767543 12958055831 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 12577377882 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 372312201256 :=
  @joinLow rowCost 1152 0 1152 64 359734823374 12577377882 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12191966510 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 384504167766 :=
  @joinLow rowCost 1152 0 1216 64 372312201256 12191966510 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial47
