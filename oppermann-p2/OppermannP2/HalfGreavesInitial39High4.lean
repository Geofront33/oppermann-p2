import OppermannP2.HalfGreavesInitial39High3

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (479562415992, 201617538088) = (486648967199, 223096733796) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2176 (0,0) = (486648967199, 223096733796) :=
  @joinHigh rowCost 0 128 2048 (0,0) (479562415992, 201617538088) (486648967199, 223096733796) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial39
