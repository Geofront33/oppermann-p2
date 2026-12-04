import OppermannP2.HalfGreavesInitial44High0

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (279737979633, 20017797225) = (300115068366, 27519870421) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 640 (0,0) = (300115068366, 27519870421) :=
  @joinHigh rowCost 2176 128 512 (0,0) (279737979633, 20017797225) (300115068366, 27519870421) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (300115068366, 27519870421) = (324034043753, 35619131873) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 768 (0,0) = (324034043753, 35619131873) :=
  @joinHigh rowCost 2048 128 640 (0,0) (300115068366, 27519870421) (324034043753, 35619131873) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (324034043753, 35619131873) = (335648885521, 44352903281) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 896 (0,0) = (335648885521, 44352903281) :=
  @joinHigh rowCost 1920 128 768 (0,0) (324034043753, 35619131873) (335648885521, 44352903281) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (335648885521, 44352903281) = (351648962689, 53786817104) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1024 (0,0) = (351648962689, 53786817104) :=
  @joinHigh rowCost 1792 128 896 (0,0) (335648885521, 44352903281) (351648962689, 53786817104) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Initial44
