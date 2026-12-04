import OppermannP2.HalfGreavesInitial43High1

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (359826845542, 56478701966) = (369223552900, 67024316752) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1152 (0,0) = (369223552900, 67024316752) :=
  @joinHigh rowCost 1536 128 1024 (0,0) (359826845542, 56478701966) (369223552900, 67024316752) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (369223552900, 67024316752) = (378378486641, 78171923767) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1280 (0,0) = (378378486641, 78171923767) :=
  @joinHigh rowCost 1408 128 1152 (0,0) (369223552900, 67024316752) (378378486641, 78171923767) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (378378486641, 78171923767) = (390639350269, 89994400031) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1408 (0,0) = (390639350269, 89994400031) :=
  @joinHigh rowCost 1280 128 1280 (0,0) (378378486641, 78171923767) (390639350269, 89994400031) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (390639350269, 89994400031) = (401431452726, 102562115775) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1536 (0,0) = (401431452726, 102562115775) :=
  @joinHigh rowCost 1152 128 1408 (0,0) (390639350269, 89994400031) (401431452726, 102562115775) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Initial43
