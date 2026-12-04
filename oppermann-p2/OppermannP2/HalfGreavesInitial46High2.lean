import OppermannP2.HalfGreavesInitial46High1

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (336359877355, 48950888428) = (345143755972, 58019880380) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1152 (0,0) = (345143755972, 58019880380) :=
  @joinHigh rowCost 1920 128 1024 (0,0) (336359877355, 48950888428) (345143755972, 58019880380) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (345143755972, 58019880380) = (353701628816, 67583736350) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 1280 (0,0) = (353701628816, 67583736350) :=
  @joinHigh rowCost 1792 128 1152 (0,0) (345143755972, 58019880380) (353701628816, 67583736350) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (353701628816, 67583736350) = (365162870903, 77700949953) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1408 (0,0) = (365162870903, 77700949953) :=
  @joinHigh rowCost 1664 128 1280 (0,0) (353701628816, 67583736350) (365162870903, 77700949953) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (365162870903, 77700949953) = (375251140591, 88427122934) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1536 (0,0) = (375251140591, 88427122934) :=
  @joinHigh rowCost 1536 128 1408 (0,0) (365162870903, 77700949953) (375251140591, 88427122934) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Initial46
