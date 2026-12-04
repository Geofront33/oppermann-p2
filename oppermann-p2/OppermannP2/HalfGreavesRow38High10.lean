import OppermannP2.HalfGreavesRow38High9

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (243738260217, 116740315581) = (244998481371, 121486542974) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 5248 (0,0) = (244998481371, 121486542974) :=
  @joinHigh rowCost 3712 128 5120 (0,0) (243738260217, 116740315581) (244998481371, 121486542974) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (244998481371, 121486542974) = (246217247547, 126351165758) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 5376 (0,0) = (246217247547, 126351165758) :=
  @joinHigh rowCost 3584 128 5248 (0,0) (244998481371, 121486542974) (246217247547, 126351165758) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (246217247547, 126351165758) = (247405306261, 131338485209) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 5504 (0,0) = (247405306261, 131338485209) :=
  @joinHigh rowCost 3456 128 5376 (0,0) (246217247547, 126351165758) (247405306261, 131338485209) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (247405306261, 131338485209) = (248582274926, 136452921449) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 5632 (0,0) = (248582274926, 136452921449) :=
  @joinHigh rowCost 3328 128 5504 (0,0) (247405306261, 131338485209) (248582274926, 136452921449) throughHigh3456 high3328

end OppermannP2.HalfGreaves.MixedPhysical.Row38
