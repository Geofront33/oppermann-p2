import OppermannP2.HalfGreavesTenthLow3

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 9113548532 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 221116710522 :=
  @joinLow rowCost 1536 0 1024 64 212003161990 9113548532 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8827570395 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 229944280917 :=
  @joinLow rowCost 1536 0 1088 64 221116710522 8827570395 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8566157544 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 238510438461 :=
  @joinLow rowCost 1536 0 1152 64 229944280917 8566157544 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8322440652 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 246832879113 :=
  @joinLow rowCost 1536 0 1216 64 238510438461 8322440652 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Tenth
