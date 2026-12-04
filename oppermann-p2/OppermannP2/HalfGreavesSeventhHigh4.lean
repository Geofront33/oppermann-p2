import OppermannP2.HalfGreavesSeventhHigh3

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (306605479077, 73246630347) = (311136224930, 80188444864) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2176 (0,0) = (311136224930, 80188444864) :=
  @joinHigh rowCost 2816 128 2048 (0,0) (306605479077, 73246630347) (311136224930, 80188444864) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (311136224930, 80188444864) = (315264166498, 87389689311) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2304 (0,0) = (315264166498, 87389689311) :=
  @joinHigh rowCost 2688 128 2176 (0,0) (311136224930, 80188444864) (315264166498, 87389689311) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (315264166498, 87389689311) = (319062530780, 94853618772) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2432 (0,0) = (319062530780, 94853618772) :=
  @joinHigh rowCost 2560 128 2304 (0,0) (315264166498, 87389689311) (319062530780, 94853618772) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (319062530780, 94853618772) = (322484516626, 102584410078) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2560 (0,0) = (322484516626, 102584410078) :=
  @joinHigh rowCost 2432 128 2432 (0,0) (319062530780, 94853618772) (322484516626, 102584410078) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Seventh
