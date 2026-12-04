import OppermannP2.HalfGreavesInitial50High3

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (374058684474, 113863826938) = (379586194415, 125114499535) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 2176 (0,0) = (379586194415, 125114499535) :=
  @joinHigh rowCost 1408 128 2048 (0,0) (374058684474, 113863826938) (379586194415, 125114499535) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (379586194415, 125114499535) = (384622283127, 136874445930) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2304 (0,0) = (384622283127, 136874445930) :=
  @joinHigh rowCost 1280 128 2176 (0,0) (379586194415, 125114499535) (384622283127, 136874445930) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (384622283127, 136874445930) = (389256287551, 149161272076) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2432 (0,0) = (389256287551, 149161272076) :=
  @joinHigh rowCost 1152 128 2304 (0,0) (384622283127, 136874445930) (389256287551, 149161272076) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (389256287551, 149161272076) = (393431110284, 161995449158) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2560 (0,0) = (393431110284, 161995449158) :=
  @joinHigh rowCost 1024 128 2432 (0,0) (389256287551, 149161272076) (393431110284, 161995449158) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Initial50
