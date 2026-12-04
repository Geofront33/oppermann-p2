import OppermannP2.HalfGreavesRow37High1

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (170028069872, 11897584122) = (174468272250, 13983003636) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 1152 (0,0) = (174468272250, 13983003636) :=
  @joinHigh rowCost 7680 128 1024 (0,0) (170028069872, 11897584122) (174468272250, 13983003636) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (174468272250, 13983003636) = (178794229951, 16149794285) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 1280 (0,0) = (178794229951, 16149794285) :=
  @joinHigh rowCost 7552 128 1152 (0,0) (174468272250, 13983003636) (178794229951, 16149794285) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (178794229951, 16149794285) = (184587824852, 18407444630) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 1408 (0,0) = (184587824852, 18407444630) :=
  @joinHigh rowCost 7424 128 1280 (0,0) (178794229951, 16149794285) (184587824852, 18407444630) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (184587824852, 18407444630) = (189687389750, 20762413282) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 1536 (0,0) = (189687389750, 20762413282) :=
  @joinHigh rowCost 7296 128 1408 (0,0) (184587824852, 18407444630) (189687389750, 20762413282) throughHigh7424 high7296

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
