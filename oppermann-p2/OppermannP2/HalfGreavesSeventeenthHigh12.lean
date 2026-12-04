import OppermannP2.HalfGreavesSeventeenthHigh11

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (330838963956, 319599152650) = (332737168585, 334350245364) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6272 (0,0) = (332737168585, 334350245364) :=
  @joinHigh rowCost 0 128 6144 (0,0) (330838963956, 319599152650) (332737168585, 334350245364) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Seventeenth
