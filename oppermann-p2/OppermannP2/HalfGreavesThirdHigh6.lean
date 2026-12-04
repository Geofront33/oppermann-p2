import OppermannP2.HalfGreavesThirdHigh5

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (360205065025, 159971655086) = (363872990304, 171110568887) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3200 (0,0) = (363872990304, 171110568887) :=
  @joinHigh rowCost 1280 128 3072 (0,0) (360205065025, 159971655086) (363872990304, 171110568887) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (363872990304, 171110568887) = (368739897286, 182745647136) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 3328 (0,0) = (368739897286, 182745647136) :=
  @joinHigh rowCost 1152 128 3200 (0,0) (363872990304, 171110568887) (368739897286, 182745647136) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (368739897286, 182745647136) = (371748990704, 194882551647) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 3456 (0,0) = (371748990704, 194882551647) :=
  @joinHigh rowCost 1024 128 3328 (0,0) (368739897286, 182745647136) (371748990704, 194882551647) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (371748990704, 194882551647) = (376375758108, 207559988088) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 3584 (0,0) = (376375758108, 207559988088) :=
  @joinHigh rowCost 896 128 3456 (0,0) (371748990704, 194882551647) (376375758108, 207559988088) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Third
