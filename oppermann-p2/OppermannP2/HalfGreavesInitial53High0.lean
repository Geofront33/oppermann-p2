import OppermannP2.HalfGreavesInitial53Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (0, 0) = (170519059316, 2080261412) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 128 (0,0) = (170519059316, 2080261412) :=
  high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (170519059316, 2080261412) = (181000659975, 5565308588) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 256 (0,0) = (181000659975, 5565308588) :=
  @joinHigh rowCost 3712 128 128 (0,0) (170519059316, 2080261412) (181000659975, 5565308588) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (181000659975, 5565308588) = (198813853677, 9350481572) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 384 (0,0) = (198813853677, 9350481572) :=
  @joinHigh rowCost 3584 128 256 (0,0) (181000659975, 5565308588) (198813853677, 9350481572) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (198813853677, 9350481572) = (232235303846, 13667605154) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 512 (0,0) = (232235303846, 13667605154) :=
  @joinHigh rowCost 3456 128 384 (0,0) (198813853677, 9350481572) (232235303846, 13667605154) throughHigh3584 high3456

end OppermannP2.HalfGreaves.Reduced.Initial53
