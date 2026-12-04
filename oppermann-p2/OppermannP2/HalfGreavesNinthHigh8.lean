import OppermannP2.HalfGreavesNinthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (341152945541, 202785026641) = (343003762220, 214003170087) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4224 (0,0) = (343003762220, 214003170087) :=
  @joinHigh rowCost 1024 128 4096 (0,0) (341152945541, 202785026641) (343003762220, 214003170087) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (343003762220, 214003170087) = (345569338162, 225673326431) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4352 (0,0) = (345569338162, 225673326431) :=
  @joinHigh rowCost 896 128 4224 (0,0) (343003762220, 214003170087) (345569338162, 225673326431) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (345569338162, 225673326431) = (347829199460, 237846759827) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4480 (0,0) = (347829199460, 237846759827) :=
  @joinHigh rowCost 768 128 4352 (0,0) (345569338162, 225673326431) (347829199460, 237846759827) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (347829199460, 237846759827) = (349948614099, 250532777270) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4608 (0,0) = (349948614099, 250532777270) :=
  @joinHigh rowCost 640 128 4480 (0,0) (347829199460, 237846759827) (349948614099, 250532777270) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Ninth
