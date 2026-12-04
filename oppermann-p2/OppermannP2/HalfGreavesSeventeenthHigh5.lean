import OppermannP2.HalfGreavesSeventeenthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (277064162172, 73101657078) = (279781482633, 78615583420) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2688 (0,0) = (279781482633, 78615583420) :=
  @joinHigh rowCost 3584 128 2560 (0,0) (277064162172, 73101657078) (279781482633, 78615583420) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (279781482633, 78615583420) = (282278441849, 84293637105) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2816 (0,0) = (282278441849, 84293637105) :=
  @joinHigh rowCost 3456 128 2688 (0,0) (279781482633, 78615583420) (282278441849, 84293637105) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (282278441849, 84293637105) = (284648717414, 90138933208) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2944 (0,0) = (284648717414, 90138933208) :=
  @joinHigh rowCost 3328 128 2816 (0,0) (282278441849, 84293637105) (284648717414, 90138933208) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (284648717414, 90138933208) = (286879721170, 96155514156) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3072 (0,0) = (286879721170, 96155514156) :=
  @joinHigh rowCost 3200 128 2944 (0,0) (284648717414, 90138933208) (286879721170, 96155514156) throughHigh3328 high3200

end OppermannP2.HalfGreaves.Reduced.Seventeenth
