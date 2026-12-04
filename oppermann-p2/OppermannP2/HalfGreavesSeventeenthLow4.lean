import OppermannP2.HalfGreavesSeventeenthLow3

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8270377367 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 217638077401 :=
  @joinLow rowCost 1536 0 1024 64 209367700034 8270377367 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8042515575 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 225680592976 :=
  @joinLow rowCost 1536 0 1088 64 217638077401 8042515575 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7836023143 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 233516616119 :=
  @joinLow rowCost 1536 0 1152 64 225680592976 7836023143 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7644554750 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 241161170869 :=
  @joinLow rowCost 1536 0 1216 64 233516616119 7644554750 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Seventeenth
