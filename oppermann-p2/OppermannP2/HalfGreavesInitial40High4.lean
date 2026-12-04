import OppermannP2.HalfGreavesInitial40High3

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (467573355592, 189962757500) = (474482743019, 210013345122) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 2176 (0,0) = (474482743019, 210013345122) :=
  @joinHigh rowCost 128 128 2048 (0,0) (467573355592, 189962757500) (474482743019, 210013345122) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (474482743019, 210013345122) = (480777853909, 231249857100) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 2304 (0,0) = (480777853909, 231249857100) :=
  @joinHigh rowCost 0 128 2176 (0,0) (474482743019, 210013345122) (480777853909, 231249857100) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial40
