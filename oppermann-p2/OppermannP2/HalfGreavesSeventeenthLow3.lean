import OppermannP2.HalfGreavesSeventeenthLow2

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9509337728 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182641725017 :=
  @joinLow rowCost 1536 0 768 64 173132387289 9509337728 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9199532679 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191841257696 :=
  @joinLow rowCost 1536 0 832 64 182641725017 9199532679 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8896636652 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200737894348 :=
  @joinLow rowCost 1536 0 896 64 191841257696 8896636652 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8629805686 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 209367700034 :=
  @joinLow rowCost 1536 0 960 64 200737894348 8629805686 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Seventeenth
