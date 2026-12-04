import OppermannP2.HalfGreavesTenthLow1

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11999281743 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139192521680 :=
  @joinLow rowCost 1536 0 512 64 127193239937 11999281743 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11523481533 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150716003213 :=
  @joinLow rowCost 1536 0 576 64 139192521680 11523481533 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 11097027214 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161813030427 :=
  @joinLow rowCost 1536 0 640 64 150716003213 11097027214 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10713113682 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172526144109 :=
  @joinLow rowCost 1536 0 704 64 161813030427 10713113682 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Tenth
