import OppermannP2.HalfGreavesInitial50High1

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (309451087166, 41050955619) = (317532255494, 48590027837) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 1152 (0,0) = (317532255494, 48590027837) :=
  @joinHigh rowCost 2432 128 1024 (0,0) (309451087166, 41050955619) (317532255494, 48590027837) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (317532255494, 48590027837) = (325405498511, 56519547148) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1280 (0,0) = (325405498511, 56519547148) :=
  @joinHigh rowCost 2304 128 1152 (0,0) (317532255494, 48590027837) (325405498511, 56519547148) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (325405498511, 56519547148) = (335949841231, 64884550669) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1408 (0,0) = (335949841231, 64884550669) :=
  @joinHigh rowCost 2176 128 1280 (0,0) (325405498511, 56519547148) (335949841231, 64884550669) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (335949841231, 64884550669) = (345231049344, 73727084808) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1536 (0,0) = (345231049344, 73727084808) :=
  @joinHigh rowCost 2048 128 1408 (0,0) (335949841231, 64884550669) (345231049344, 73727084808) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Initial50
