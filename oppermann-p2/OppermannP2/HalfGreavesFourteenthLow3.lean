import OppermannP2.HalfGreavesFourteenthLow2

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9804131203 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182016439785 :=
  @joinLow rowCost 1536 0 768 64 172212308582 9804131203 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9482082655 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191498522440 :=
  @joinLow rowCost 1536 0 832 64 182016439785 9482082655 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9167511155 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200666033595 :=
  @joinLow rowCost 1536 0 896 64 191498522440 9167511155 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8890451936 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 209556485531 :=
  @joinLow rowCost 1536 0 960 64 200666033595 8890451936 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Fourteenth
