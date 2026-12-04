import OppermannP2.HalfGreavesSecondHigh5

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc secondCost 1152 128 (366658003491, 166844545995) = (370447889267, 178543278500) := by decide +kernel
theorem throughHigh1152 : highAcc secondCost 1152 3200 (0,0) = (370447889267, 178543278500) :=
  @joinHigh secondCost 1152 128 3072 (0,0) (366658003491, 166844545995) (370447889267, 178543278500) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc secondCost 1024 128 (370447889267, 178543278500) = (375324517861, 190771873288) := by decide +kernel
theorem throughHigh1024 : highAcc secondCost 1024 3328 (0,0) = (375324517861, 190771873288) :=
  @joinHigh secondCost 1024 128 3200 (0,0) (370447889267, 178543278500) (375324517861, 190771873288) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc secondCost 896 128 (375324517861, 190771873288) = (378531877267, 203546757499) := by decide +kernel
theorem throughHigh896 : highAcc secondCost 896 3456 (0,0) = (378531877267, 203546757499) :=
  @joinHigh secondCost 896 128 3328 (0,0) (375324517861, 190771873288) (378531877267, 203546757499) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc secondCost 768 128 (378531877267, 203546757499) = (382847913744, 216897246154) := by decide +kernel
theorem throughHigh768 : highAcc secondCost 768 3584 (0,0) = (382847913744, 216897246154) :=
  @joinHigh secondCost 768 128 3456 (0,0) (378531877267, 203546757499) (382847913744, 216897246154) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Second
