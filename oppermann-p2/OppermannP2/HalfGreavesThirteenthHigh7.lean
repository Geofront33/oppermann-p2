import OppermannP2.HalfGreavesThirteenthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (312452052630, 139853370942) = (314329417611, 147994618700) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3712 (0,0) = (314329417611, 147994618700) :=
  @joinHigh rowCost 2048 128 3584 (0,0) (312452052630, 139853370942) (314329417611, 147994618700) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (314329417611, 147994618700) = (316124464516, 156401956656) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3840 (0,0) = (316124464516, 156401956656) :=
  @joinHigh rowCost 1920 128 3712 (0,0) (314329417611, 147994618700) (316124464516, 156401956656) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (316124464516, 156401956656) = (317996977848, 165088433803) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 3968 (0,0) = (317996977848, 165088433803) :=
  @joinHigh rowCost 1792 128 3840 (0,0) (316124464516, 156401956656) (317996977848, 165088433803) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (317996977848, 165088433803) = (320785605508, 174084332025) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4096 (0,0) = (320785605508, 174084332025) :=
  @joinHigh rowCost 1664 128 3968 (0,0) (317996977848, 165088433803) (320785605508, 174084332025) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Thirteenth
