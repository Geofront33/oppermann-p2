import OppermannP2.HalfGreavesInitial48High5

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (427767670739, 242858737665) = (432189204144, 261155729819) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3200 (0,0) = (432189204144, 261155729819) :=
  @joinHigh rowCost 128 128 3072 (0,0) (427767670739, 242858737665) (432189204144, 261155729819) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (432189204144, 261155729819) = (437878604171, 280497631907) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3328 (0,0) = (437878604171, 280497631907) :=
  @joinHigh rowCost 0 128 3200 (0,0) (432189204144, 261155729819) (437878604171, 280497631907) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial48
