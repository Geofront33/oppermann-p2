import OppermannP2.HalfGreavesRow38High14

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (265474197965, 240829888197) = (267079688373, 249285245712) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7808 (0,0) = (267079688373, 249285245712) :=
  @joinHigh rowCost 1152 128 7680 (0,0) (265474197965, 240829888197) (267079688373, 249285245712) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (267079688373, 249285245712) = (268816132382, 258072844042) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7936 (0,0) = (268816132382, 258072844042) :=
  @joinHigh rowCost 1024 128 7808 (0,0) (267079688373, 249285245712) (268816132382, 258072844042) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (268816132382, 258072844042) = (270673701489, 267219484678) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 8064 (0,0) = (270673701489, 267219484678) :=
  @joinHigh rowCost 896 128 7936 (0,0) (268816132382, 258072844042) (270673701489, 267219484678) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (270673701489, 267219484678) = (272643421358, 276754462125) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 8192 (0,0) = (272643421358, 276754462125) :=
  @joinHigh rowCost 768 128 8064 (0,0) (270673701489, 267219484678) (272643421358, 276754462125) throughHigh896 high768

end OppermannP2.HalfGreaves.MixedPhysical.Row38
