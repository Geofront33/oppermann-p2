import OppermannP2.HalfGreavesInitial52High2

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (331952932062, 67720019663) = (339786231842, 76223237834) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1664 (0,0) = (339786231842, 76223237834) :=
  @joinHigh rowCost 2176 128 1536 (0,0) (331952932062, 67720019663) (339786231842, 76223237834) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (339786231842, 76223237834) = (347348596287, 85151321594) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 1792 (0,0) = (347348596287, 85151321594) :=
  @joinHigh rowCost 2048 128 1664 (0,0) (339786231842, 76223237834) (347348596287, 85151321594) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (347348596287, 85151321594) = (353738375154, 94499315483) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1920 (0,0) = (353738375154, 94499315483) :=
  @joinHigh rowCost 1920 128 1792 (0,0) (347348596287, 85151321594) (353738375154, 94499315483) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (353738375154, 94499315483) = (359671811994, 104276323353) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 2048 (0,0) = (359671811994, 104276323353) :=
  @joinHigh rowCost 1792 128 1920 (0,0) (353738375154, 94499315483) (359671811994, 104276323353) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Initial52
