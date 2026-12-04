import OppermannP2.HalfGreavesInitial48High0

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (256426481330, 16742918332) = (275105479336, 22987274300) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 640 (0,0) = (275105479336, 22987274300) :=
  @joinHigh rowCost 2688 128 512 (0,0) (256426481330, 16742918332) (275105479336, 22987274300) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (275105479336, 22987274300) = (297031206774, 29712578471) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 768 (0,0) = (297031206774, 29712578471) :=
  @joinHigh rowCost 2560 128 640 (0,0) (275105479336, 22987274300) (297031206774, 29712578471) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (297031206774, 29712578471) = (307678145061, 36946669589) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 896 (0,0) = (307678145061, 36946669589) :=
  @joinHigh rowCost 2432 128 768 (0,0) (297031206774, 29712578471) (307678145061, 36946669589) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (307678145061, 36946669589) = (322344882465, 44740083904) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1024 (0,0) = (322344882465, 44740083904) :=
  @joinHigh rowCost 2304 128 896 (0,0) (307678145061, 36946669589) (322344882465, 44740083904) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Initial48
