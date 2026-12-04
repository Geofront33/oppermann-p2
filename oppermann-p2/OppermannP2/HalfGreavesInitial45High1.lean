import OppermannP2.HalfGreavesInitial45High0

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (273521580085, 19114362069) = (293445844625, 26268544725) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 640 (0,0) = (293445844625, 26268544725) :=
  @joinHigh rowCost 2304 128 512 (0,0) (273521580085, 19114362069) (293445844625, 26268544725) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (293445844625, 26268544725) = (316833287225, 33987253824) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 768 (0,0) = (316833287225, 33987253824) :=
  @joinHigh rowCost 2176 128 640 (0,0) (293445844625, 26268544725) (316833287225, 33987253824) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (316833287225, 33987253824) = (328190021398, 42305066156) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 896 (0,0) = (328190021398, 42305066156) :=
  @joinHigh rowCost 2048 128 768 (0,0) (316833287225, 33987253824) (328190021398, 42305066156) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (328190021398, 42305066156) = (343834541296, 51283280889) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 1024 (0,0) = (343834541296, 51283280889) :=
  @joinHigh rowCost 1920 128 896 (0,0) (328190021398, 42305066156) (343834541296, 51283280889) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Initial45
