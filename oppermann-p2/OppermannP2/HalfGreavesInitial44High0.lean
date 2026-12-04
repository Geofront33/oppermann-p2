import OppermannP2.HalfGreavesInitial44Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (0, 0) = (205397957813, 3025779147) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 128 (0,0) = (205397957813, 3025779147) :=
  high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (205397957813, 3025779147) = (218023522243, 8112870113) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 256 (0,0) = (218023522243, 8112870113) :=
  @joinHigh rowCost 2560 128 128 (0,0) (205397957813, 3025779147) (218023522243, 8112870113) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (218023522243, 8112870113) = (239480323747, 13661436056) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 384 (0,0) = (239480323747, 13661436056) :=
  @joinHigh rowCost 2432 128 256 (0,0) (218023522243, 8112870113) (239480323747, 13661436056) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (239480323747, 13661436056) = (279737979633, 20017797225) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 512 (0,0) = (279737979633, 20017797225) :=
  @joinHigh rowCost 2304 128 384 (0,0) (239480323747, 13661436056) (279737979633, 20017797225) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Initial44
