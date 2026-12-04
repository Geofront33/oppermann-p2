import OppermannP2.HalfGreavesSixteenthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (246593606674, 35883022237) = (252412629369, 40221981793) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1664 (0,0) = (252412629369, 40221981793) :=
  @joinHigh rowCost 4480 128 1536 (0,0) (246593606674, 35883022237) (252412629369, 40221981793) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (252412629369, 40221981793) = (258030385813, 44740979575) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1792 (0,0) = (258030385813, 44740979575) :=
  @joinHigh rowCost 4352 128 1664 (0,0) (252412629369, 40221981793) (258030385813, 44740979575) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (258030385813, 44740979575) = (262777078686, 49432650865) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1920 (0,0) = (262777078686, 49432650865) :=
  @joinHigh rowCost 4224 128 1792 (0,0) (258030385813, 44740979575) (262777078686, 49432650865) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (262777078686, 49432650865) = (267184774624, 54296408003) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2048 (0,0) = (267184774624, 54296408003) :=
  @joinHigh rowCost 4096 128 1920 (0,0) (262777078686, 49432650865) (267184774624, 54296408003) throughHigh4224 high4096

end OppermannP2.HalfGreaves.Reduced.Sixteenth
