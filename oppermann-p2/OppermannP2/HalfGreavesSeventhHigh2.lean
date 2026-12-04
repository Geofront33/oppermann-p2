import OppermannP2.HalfGreavesSeventhHigh1

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (253648432104, 27067818301) = (260272340569, 31952367329) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1152 (0,0) = (260272340569, 31952367329) :=
  @joinHigh rowCost 3840 128 1024 (0,0) (253648432104, 27067818301) (260272340569, 31952367329) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (260272340569, 31952367329) = (266725818452, 37063454449) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 1280 (0,0) = (266725818452, 37063454449) :=
  @joinHigh rowCost 3712 128 1152 (0,0) (260272340569, 31952367329) (266725818452, 37063454449) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (266725818452, 37063454449) = (275368722321, 42426195934) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 1408 (0,0) = (275368722321, 42426195934) :=
  @joinHigh rowCost 3584 128 1280 (0,0) (266725818452, 37063454449) (275368722321, 42426195934) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (275368722321, 42426195934) = (282976269954, 48063182265) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1536 (0,0) = (282976269954, 48063182265) :=
  @joinHigh rowCost 3456 128 1408 (0,0) (275368722321, 42426195934) (282976269954, 48063182265) throughHigh3584 high3456

end OppermannP2.HalfGreaves.Reduced.Seventh
