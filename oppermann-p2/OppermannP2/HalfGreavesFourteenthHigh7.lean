import OppermannP2.HalfGreavesFourteenthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (307857169503, 135046498881) = (309706926175, 142864901225) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3712 (0,0) = (309706926175, 142864901225) :=
  @joinHigh rowCost 2176 128 3584 (0,0) (307857169503, 135046498881) (309706926175, 142864901225) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (309706926175, 142864901225) = (311475575332, 150933391793) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3840 (0,0) = (311475575332, 150933391793) :=
  @joinHigh rowCost 2048 128 3712 (0,0) (309706926175, 142864901225) (311475575332, 150933391793) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (311475575332, 150933391793) = (313320551703, 159263839562) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3968 (0,0) = (313320551703, 159263839562) :=
  @joinHigh rowCost 1920 128 3840 (0,0) (311475575332, 150933391793) (313320551703, 159263839562) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (313320551703, 159263839562) = (316068170133, 167884544998) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4096 (0,0) = (316068170133, 167884544998) :=
  @joinHigh rowCost 1792 128 3968 (0,0) (313320551703, 159263839562) (316068170133, 167884544998) throughHigh1920 high1792

end OppermannP2.HalfGreaves.Reduced.Fourteenth
