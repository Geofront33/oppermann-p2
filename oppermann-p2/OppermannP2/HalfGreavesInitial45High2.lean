import OppermannP2.HalfGreavesInitial45High1

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (343834541296, 51283280889) = (352813617216, 60807870397) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1152 (0,0) = (352813617216, 60807870397) :=
  @joinHigh rowCost 1792 128 1024 (0,0) (343834541296, 51283280889) (352813617216, 60807870397) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (352813617216, 60807870397) = (361561665012, 70859728039) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1280 (0,0) = (361561665012, 70859728039) :=
  @joinHigh rowCost 1664 128 1152 (0,0) (352813617216, 60807870397) (361561665012, 70859728039) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (361561665012, 70859728039) = (373277601368, 81501637893) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1408 (0,0) = (373277601368, 81501637893) :=
  @joinHigh rowCost 1536 128 1280 (0,0) (361561665012, 70859728039) (373277601368, 81501637893) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (373277601368, 81501637893) = (383590054827, 92793579321) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1536 (0,0) = (383590054827, 92793579321) :=
  @joinHigh rowCost 1408 128 1408 (0,0) (373277601368, 81501637893) (383590054827, 92793579321) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Initial45
