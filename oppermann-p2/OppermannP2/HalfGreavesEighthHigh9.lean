import OppermannP2.HalfGreavesEighthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (355671706477, 261366384174) = (358478592112, 275367502054) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4736 (0,0) = (358478592112, 275367502054) :=
  @joinHigh rowCost 384 128 4608 (0,0) (355671706477, 261366384174) (358478592112, 275367502054) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (358478592112, 275367502054) = (362141946410, 290075816477) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4864 (0,0) = (362141946410, 290075816477) :=
  @joinHigh rowCost 256 128 4736 (0,0) (358478592112, 275367502054) (362141946410, 290075816477) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (362141946410, 290075816477) = (366023660034, 305565512663) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 4992 (0,0) = (366023660034, 305565512663) :=
  @joinHigh rowCost 128 128 4864 (0,0) (362141946410, 290075816477) (366023660034, 305565512663) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (366023660034, 305565512663) = (370721540983, 321941323380) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5120 (0,0) = (370721540983, 321941323380) :=
  @joinHigh rowCost 0 128 4992 (0,0) (366023660034, 305565512663) (370721540983, 321941323380) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Eighth
