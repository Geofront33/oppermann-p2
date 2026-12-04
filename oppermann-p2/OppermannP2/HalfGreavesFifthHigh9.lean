import OppermannP2.HalfGreavesFifthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (387506109870, 303002976932) = (389447896443, 320258485016) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 4736 (0,0) = (389447896443, 320258485016) :=
  @joinHigh rowCost 0 128 4608 (0,0) (387506109870, 303002976932) (389447896443, 320258485016) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Fifth
