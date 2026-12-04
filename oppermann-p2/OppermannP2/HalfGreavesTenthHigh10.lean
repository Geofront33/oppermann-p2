import OppermannP2.HalfGreavesTenthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (354212371485, 294212767575) = (357413256595, 309349201470) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5248 (0,0) = (357413256595, 309349201470) :=
  @joinHigh rowCost 128 128 5120 (0,0) (354212371485, 294212767575) (357413256595, 309349201470) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (357413256595, 309349201470) = (361490199752, 325328425309) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5376 (0,0) = (361490199752, 325328425309) :=
  @joinHigh rowCost 0 128 5248 (0,0) (357413256595, 309349201470) (361490199752, 325328425309) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Tenth
