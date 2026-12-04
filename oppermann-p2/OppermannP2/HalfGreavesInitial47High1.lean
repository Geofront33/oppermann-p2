import OppermannP2.HalfGreavesInitial47High0

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (261882363912, 17481820470) = (280958787406, 24009131792) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 640 (0,0) = (280958787406, 24009131792) :=
  @joinHigh rowCost 2560 128 512 (0,0) (261882363912, 17481820470) (280958787406, 24009131792) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (280958787406, 24009131792) = (303351019684, 31043093251) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 768 (0,0) = (303351019684, 31043093251) :=
  @joinHigh rowCost 2432 128 640 (0,0) (280958787406, 24009131792) (303351019684, 31043093251) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (303351019684, 31043093251) = (314224488573, 38613570670) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 896 (0,0) = (314224488573, 38613570670) :=
  @joinHigh rowCost 2304 128 768 (0,0) (303351019684, 31043093251) (314224488573, 38613570670) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (314224488573, 38613570670) = (329203284220, 46774359210) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 1024 (0,0) = (329203284220, 46774359210) :=
  @joinHigh rowCost 2176 128 896 (0,0) (314224488573, 38613570670) (329203284220, 46774359210) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Initial47
