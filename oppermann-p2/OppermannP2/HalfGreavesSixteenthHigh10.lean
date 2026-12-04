import OppermannP2.HalfGreavesSixteenthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (322727244624, 230992556793) = (324422121683, 241958141662) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5248 (0,0) = (324422121683, 241958141662) :=
  @joinHigh rowCost 896 128 5120 (0,0) (322727244624, 230992556793) (324422121683, 241958141662) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (324422121683, 241958141662) = (326409070388, 253382400424) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5376 (0,0) = (326409070388, 253382400424) :=
  @joinHigh rowCost 768 128 5248 (0,0) (324422121683, 241958141662) (326409070388, 253382400424) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (326409070388, 253382400424) = (327772462157, 265273622407) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5504 (0,0) = (327772462157, 265273622407) :=
  @joinHigh rowCost 640 128 5376 (0,0) (326409070388, 253382400424) (327772462157, 265273622407) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (327772462157, 265273622407) = (329950724514, 277684727177) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5632 (0,0) = (329950724514, 277684727177) :=
  @joinHigh rowCost 512 128 5504 (0,0) (327772462157, 265273622407) (329950724514, 277684727177) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Sixteenth
