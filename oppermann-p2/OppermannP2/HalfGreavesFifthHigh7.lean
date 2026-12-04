import OppermannP2.HalfGreavesFifthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (363617257833, 190641584434) = (366335045506, 202610236851) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 3712 (0,0) = (366335045506, 202610236851) :=
  @joinHigh rowCost 1024 128 3584 (0,0) (363617257833, 190641584434) (366335045506, 202610236851) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (366335045506, 202610236851) = (370079246074, 215089402483) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 3840 (0,0) = (370079246074, 215089402483) :=
  @joinHigh rowCost 896 128 3712 (0,0) (366335045506, 202610236851) (370079246074, 215089402483) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (370079246074, 215089402483) = (373150637806, 228129857342) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 3968 (0,0) = (373150637806, 228129857342) :=
  @joinHigh rowCost 768 128 3840 (0,0) (370079246074, 215089402483) (373150637806, 228129857342) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (373150637806, 228129857342) = (376228336357, 241752480103) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4096 (0,0) = (376228336357, 241752480103) :=
  @joinHigh rowCost 640 128 3968 (0,0) (373150637806, 228129857342) (376228336357, 241752480103) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Fifth
