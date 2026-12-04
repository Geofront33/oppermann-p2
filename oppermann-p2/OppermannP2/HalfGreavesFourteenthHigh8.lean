import OppermannP2.HalfGreavesFourteenthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (316068170133, 167884544998) = (317773591145, 176813771883) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4224 (0,0) = (317773591145, 176813771883) :=
  @joinHigh rowCost 1664 128 4096 (0,0) (316068170133, 167884544998) (317773591145, 176813771883) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (317773591145, 176813771883) = (320198762839, 186059095480) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4352 (0,0) = (320198762839, 186059095480) :=
  @joinHigh rowCost 1536 128 4224 (0,0) (317773591145, 176813771883) (320198762839, 186059095480) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (320198762839, 186059095480) = (322230777793, 195652980527) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4480 (0,0) = (322230777793, 195652980527) :=
  @joinHigh rowCost 1408 128 4352 (0,0) (320198762839, 186059095480) (322230777793, 195652980527) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (322230777793, 195652980527) = (324288908847, 205598843230) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4608 (0,0) = (324288908847, 205598843230) :=
  @joinHigh rowCost 1280 128 4480 (0,0) (322230777793, 195652980527) (324288908847, 205598843230) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Fourteenth
